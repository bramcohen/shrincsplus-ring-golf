import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ12Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell12_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ12
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad12_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0xa2b6dfd0a01b72e05185b9f74045fdbf
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x399ff6670a507e5ccc0f8c19108822131c
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x19769db7212eec2dd83d9d3e6370a1c27fb
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x551491a156a43d7fafa9761bc1c6fad23a9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xd1914617c9426a7a65b5b85338add0095da
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1b7d54ec0abeca7f149306f189fe274c99bc
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3449a8fbf5d08efff414b9ab695c4970bbee
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x5d0510830501505e1a4a4f495227504c4b1c
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x23b0a9c3858a5ca5b1694c69620d7f65bb0
         | 1 => 0x20d46cba4bcc78b585ea1d80db6ff85d60
         | 2 => 0x89e5126b974f2438136dcb773bd562e1
         | 3 => 0x11a0a08f6327380cddf871dd0d2f066
         | 4 => 0x195d78ccb47417a666df123d99c1c
         | 5 => 0x1b7161b1362a96b7018f7547a0b
         | 6 => 0x18578fa9676aa9f6a0f844bcb
         | 7 => 0x12e04f0b6c7b2abbad8d6a7
         | 8 => 0xd558cb18ccb35a792c1d
         | 9 => 0x8cf06b9af091a5ae8c
         | 10 => 0x58959ab0cbf11c7d
         | 11 => 0x35990b7e113051
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xebb8ce5f3bb5302a0867a3f6a8124f50018c
         | 1 => 0x2edcde726bf29f38b7b38427e132992e39d
         | 2 => 0x5476a78ab8aa8fa683b962ec6fe2cc352
         | 3 => 0x7212d91e51a38fd230a6d9c3ac01d3a
         | 4 => 0x7f2e06f3d435a154dc27db9b1b9ba
         | 5 => 0x770ce89f9038a0946d0fed69d73
         | 6 => 0x60f8f6002faeb592048600d7b
         | 7 => 0x4746ed464ca4ffe88f37bdd
         | 8 => 0x30960f0749bf7586f70e1
         | 9 => 0x1f4ed11403f11b464af
         | 10 => 0x1353adc6b1c9f503b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x5bac9ed5e5419a1bcddee0569dcc9f90f96e2
         | 1 => 0xba35e8f74a47c9d2e5a814b85e06063c9ec
         | 2 => 0x104f8bbae8b212b4cfa0bb9272959cfb7d
         | 3 => 0x127d11b4afd9a92dc5d0560768561dfb
         | 4 => 0x1206cd35e1fe1ca60fb0cb5e0605d9
         | 5 => 0xf697ce2c70e25f92f830045cdee
         | 6 => 0xbd4fb487346ba05175e474b19
         | 7 => 0x85c123f8d62691088b76af2
         | 8 => 0x58b74594495f171711e70
         | 9 => 0x380f25d7dd338f2c0ff
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x123a03218516e29b7a6976580aaa57f0a4037f
         | 1 => 0x1d282626f554d9524a68375867fc637288fb
         | 2 => 0x23675b7d2d61382f9616b4e477511f3ea0
         | 3 => 0x2427756fd63a2606fd75f1352a7c4add
         | 4 => 0x2076d904cc87d4457b672ffe3fb85d
         | 5 => 0x1a24205e14f52073cf6b0be29fc5
         | 6 => 0x133ebb26e057dd958e395d380f
         | 7 => 0xd33dbec84301cdaf476fd76
         | 8 => 0x892d53d2a1a00c4b4ff62
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2bcd4b25ba071a4ec6b24a6c5613a50e9a687a
         | 1 => 0x3bf45ec95f564843fc0e2da50ea86961d8fa
         | 2 => 0x41d996b485d7560c47b9d31f474e661fe6
         | 3 => 0x3e66d0a178b35ca30354ce964b7c7b65
         | 4 => 0x34ced2baad1ab2db1f577ea9c84b6b
         | 5 => 0x28aa33e6f27ee7a34419279da664
         | 6 => 0x1cfaa57d5e87c55d7623805705
         | 7 => 0x136a3e0bff77753b8b927d4f
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x5a99c97b70b7f195815c0b65c39f644aeae43f
         | 1 => 0x6ea5ec80d34c0011ca32a3c5681ba55b2361
         | 2 => 0x707e048c811b1b4eb1915bade669c0e4fa
         | 3 => 0x648ab793089a2a93554ae2dd16ae0ac1
         | 4 => 0x513ad6978cfdc494886751f57a5a37
         | 5 => 0x3c5d982bc8170dd12d777bd8e8cd
         | 6 => 0x29e3c2d63750625cee81659a27
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xaab3afa8953006b19fd39cc46c724e5818af98
         | 1 => 0xbeb41991c89480ce770742557c623477f5e6
         | 2 => 0xb619df3fdd81bf1e5f03f60fb20ebf3dbe
         | 3 => 0x9b1e0c1b0fe7fd96bda0bd0772100b34
         | 4 => 0x78a55343981e0b1b27d6221245fb3d
         | 5 => 0x570d89226bac45f692047effef95
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x12daf16cd8a04162813881398fad1937c5f73ec
         | 1 => 0x139727ac9a5fe28f3957b68ef187f2b5bd35b
         | 2 => 0x11bff86d07858c11262f98bf4a166e8082e
         | 3 => 0xe84735c546f7309bf77d68d143a55a83
         | 4 => 0xaef1421082e9c51f561c9f985ef66f
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x243244d9097c3867c1fe846ec6d7d2440
         | 3 => 0x484bbc9235fbf901c804c02b069bc88e
         | 4 => 0x2bdb98890d319193752bc644980a73f
         | 5 => 0xdfa1b758835106977b3ac4e76f7e0
         | 6 => 0x2e6afe647f9f9a06e4a131f081cd
         | 7 => 0x70fbb71289ecfb78e679261423
         | 8 => 0xde1a7b1d72df56550832b6b4
         | 9 => 0x178200a2e35b8887dcd6157
         | 10 => 0x23c29de4228b81d49197d
         | 11 => 0x323dc57af3978f525d9
         | 12 => 0x427199683675c64be
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3320fc25e5c2f118a0b6ec1307d7d744d41da
         | 1 => 0xcf95fb5b723012d82a2a842b97433252a306
         | 2 => 0x6658755897d7bcdfcc4d783a81a944b5e9d
         | 3 => 0x18eaecc52e2fe88726491ce9f128e1897d
         | 4 => 0x44fdb00329dbe6a3b7edbe6eaf51ca61
         | 5 => 0x98d5c8fdc3fe1e6d2c23f2a40ff414
         | 6 => 0x11e8b2fc5a2d1dbb0e66314608da6
         | 7 => 0x1d98ed5377c74877e160a364e96
         | 8 => 0x2c736886d5bc05ec10b2215b1
         | 9 => 0x3e09d3af8600289c124c4a2
         | 10 => 0x51c9ba6299e4d74828908
         | 11 => 0x67153751b2d2cfd7777
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x29f0ddea18d5c3bb9e89f0ca3af1c2e797cf4d6
         | 1 => 0xddbaafbbe7c33db36314aaa0e868e3402a6da
         | 2 => 0x2cf83c5d4f7948e4bd3e62aafd3a25b73fe3
         | 3 => 0x6dbb9beaa536335a22eac9d20ede9e4213
         | 4 => 0xde79ad05291a015dd140bd91bc7e3b19
         | 5 => 0x18a11d8ad9c00df4b3604839673f2ef
         | 6 => 0x274e431a6408a4d8283aea7c1f3cb
         | 7 => 0x39c9bf47a859ed8b1dfc5af8565
         | 8 => 0x4f9cfaf63e7d51fb6ffb3bc5d
         | 9 => 0x6821b4106ce14dfc2c62bb0
         | 10 => 0x829ef8852901e472256f9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1159d0bdfb9b02841a7c49799d1beabef03f0940
         | 1 => 0x371c5dba5381b2d4ba33e88d2b3fd2f0819e9d
         | 2 => 0x841e277bd36e175b89d59c3014e7a877f8b7
         | 3 => 0x1087f59ecf87f34f809af66081e1bc9ffb3
         | 4 => 0x1d19fe108c3a382fc3e2c539044b64bfd
         | 5 => 0x2e689d328fcc64180b11d8732b9da19
         | 6 => 0x446b49543c1341a66d1734e6840ad
         | 7 => 0x5eb1caa289d131f137a6ba26f9e
         | 8 => 0x7c86f093584eff2d867e231aa
         | 9 => 0x9d13727dace8233aceebf37
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x38616108cd71fd0c97bd37f15ea43193d2de8462
         | 1 => 0x8c4340fa44ae9966992b51776956728572fd74
         | 2 => 0x11edd0791284475c05b1de633983c8e27a4af
         | 3 => 0x200f7dab739b7911e0d7cad69990750c992
         | 4 => 0x33da9e5e87f4da274dfc790e2a09dea6d
         | 5 => 0x4d7a9221cb285f08e4c848066b16a86
         | 6 => 0x6c976d607115456387e690e7bdbab
         | 7 => 0x90762b75ef7f287088704b52a40
         | 8 => 0xb82165cdc8c11fe90ed2e14f7
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x88f1465ae6645fabfa5b82a1a47830563500ad01
         | 1 => 0x125416b86bc36eb73a597a61d56d6ec550ffaf8
         | 2 => 0x21cb07d4705c92892808ef26f8c424c966414
         | 3 => 0x37f3d8406f7d113e6769ba385a4da8033c7
         | 4 => 0x55478383d51097d0cddff6d2cbad6cf2e
         | 5 => 0x799fd22b7f73f9076742e3968f3cb6a
         | 6 => 0xa44d3c880c7eb192c672b70812c1a
         | 7 => 0xd442bd88db35a556ac5117dda3e
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x11d16b833e7cd339bd1bcb8b3f870bb2019bb2f56
         | 1 => 0x225b8017cb87ff71bc4a8d5d2cc8ce544d9aac2
         | 2 => 0x3abb0acbcf3ea107bbfe7172428c03ab78d6d
         | 3 => 0x5bcae5057920b69a418e1eab63db67a0aee
         | 4 => 0x85b5d7b66c9cb0becaaded2a23f508e76
         | 5 => 0xb7f35bd30c1e5128df2b739eb575bff
         | 6 => 0xf16ec392db77aae6f8bdbd89ba0c3
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x21b7e1ce278eab24317976154075304ac3a51233a
         | 1 => 0x3c11a47e071ef08951a863caaf3bbb6b47bb9e4
         | 2 => 0x60d07a26cd017c89654dad67b4f14027fca03
         | 3 => 0x908e29168dfd8480aadead679310b01effd
         | 4 => 0xcb0dc8accdc71a5c5fb12b828a31eafd9
         | 5 => 0x10f4f146d416bff515a469e57b574000
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x3bc7d26b5684f5885d1b210ebc4e89ec00e947b3c
         | 1 => 0x640814099626ac49aef7b76a56f0fa9911f06a6
         | 2 => 0x99b92d14d2b12ae5e309fa44f4cba81ac61c4
         | 3 => 0xdd1292453e03dba1a7397b0b6cd291eba05
         | 4 => 0x12d510dc9c0e7e9447ad499a7cf1a99965
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x74f6d7b9eaaae05b47d1d08435a992e8069
         | 3 => 0xe974b83de2545a15b35842226ed4e8774a
         | 4 => 0x8d9bb31b436c4d2bd47c5384a267e4838
         | 5 => 0x2d21b480333e71be836a0913fd1dc47d
         | 6 => 0x95e655d8761d76c82119a626d7b6d1
         | 7 => 0x16ce92a535c92328db9d62d90630a
         | 8 => 0x2cd6ff9efdabca55252fc4bd3fb
         | 9 => 0x4bf19a62c9346d494fa765661
         | 10 => 0x7389c32310cd59438b4874d
         | 11 => 0xa2571f4c4ba65cb552de9
         | 12 => 0xd6b636846a3352aded6
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xa53a9cfa38e49c398ab0141118518a22f4413dd
         | 1 => 0x29e72d4047be46a390dd732404e5e4ed7a2746f
         | 2 => 0x14a73fa0d2789b5c538899f5fc669a51ab22d2
         | 3 => 0x507521c899cdad0cedbc7f496e6307bd72a3
         | 4 => 0xdeca05d30e638739bfec1e459604cea691
         | 5 => 0x1ed98bf68df98a74d1c9c85724e128060
         | 6 => 0x39d86c4a556a3e05a3050b055674378
         | 7 => 0x5f9be1820b1b9b0e78ca02f0c9633
         | 8 => 0x8f9ad57aa4c995880b181cb91c2
         | 9 => 0xc871547e3acd6854469ba7455
         | 10 => 0x108466c63c8c0f8fa9f7deec
         | 11 => 0x14d1bff13618df86c9e2fd
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x8773a9a0508df7dccb9d1027f0aa01a42cef610d4
         | 1 => 0x2cbed401241ec478e234ff762a225e3bbab41209
         | 2 => 0x91341f4f6867a4066a098eeec25fb4b3ee4bc4
         | 3 => 0x1625a5b06ca9758e871b51043799fa2364c8d
         | 4 => 0x2ce8070ed7b2648327f7b35bd35f3c12ae9
         | 5 => 0x4f8d0bbd8a3eb097eda636003379460b4
         | 6 => 0x7ef7b1884e40463236c2626000bde6b
         | 7 => 0xbab04257ef5bbfc6570916b2b40e8
         | 8 => 0x101382fcc29184f5b811ad6f804a
         | 9 => 0x15076a5b3529c7fb21a2219d2c
         | 10 => 0x1a6162f3b13648e6bcf1b5e9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x3806782e74d75cf3484b00208c382ce03d42609ac7
         | 1 => 0xb1f262a7f18fb11d65fc5ad3c0cbe79a9b4d51b5
         | 2 => 0x1aaa0c6e7a444756affd0a04fe3f9321306a5ac
         | 3 => 0x35630aa565ca88e3f12a184cc00acc02f23ca
         | 4 => 0x5dfe25fd388f3a1e7269a37d8b35f8e8f98
         | 5 => 0x95e828889cf07de999e2e8af94d100607
         | 6 => 0xdd0672497da00950fe1ded6256cb8ab
         | 7 => 0x131ef3f95a3a799c281a8688a68d92
         | 8 => 0x19259ad1e88d6be540217f36e380
         | 9 => 0x1fb8e61f27994f424050c1e14a
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xb60c2f19104793f53c38edb2d85c3e49b35270c716
         | 1 => 0x1c4eaa32d48c48ae25e12f0824d0011ce93ab7f8a
         | 2 => 0x39e62a77bb8b6d79fc74277c1bd47e70399e5fc
         | 3 => 0x678baea4f6fb583a4a7bb8b03cc3fda9cbade
         | 4 => 0xa77d4af4d4ba34cefb52ef19bd8c752b5c1
         | 5 => 0xfa484499c98e27a8ce7959b50a8620275
         | 6 => 0x15ed19ab06be8d9fa6d6e6de40e62456
         | 7 => 0x1d2bdd845882e4d9762e8d557734fc
         | 8 => 0x252f48c05600f5efb911bb9335df
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x1ba305cfc31396c5f1eb9de2ae55bf5e52eafcafc37
         | 1 => 0x3b2fe177e1ec7d05855d2874a061ab5fa2e098940
         | 2 => 0x6d22f99fd62655f5422599379b0cf22ee124950
         | 3 => 0xb4b84e1048c6a6ee033bef65ebb3c2ca9724a
         | 4 => 0x113780cc1c89fc8cb3188f9100cc6ebbe349
         | 5 => 0x188e81394583c670b21a3d21714b944088
         | 6 => 0x212d261f228254f12a969bdce9114c42
         | 7 => 0x2add28514597f499e0dd1f458f1e4c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x398983f137b06a05989ca19586c730baffbd9576072
         | 1 => 0x6ef459fde0a69d08301cf89d03c0cca16a8527dd9
         | 2 => 0xbdaf30b4466fdc69a133698ec25c7aee4300222
         | 3 => 0x1287e9edae5c9f945f21d5091cadf9ce128945
         | 4 => 0x1afee7f0d8b573b935b230b36493b2e66609
         | 5 => 0x252473859f36b8d336dee0550d31ac544b
         | 6 => 0x30c0c01a0a6adb84c8459f1620a82a26
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x6ce2fc29f9aec6948210bdf4aab774ac1969b10e5e1
         | 1 => 0xc1ff7dfd18b30635151683a75f017a0d6aaf5e270
         | 2 => 0x138b371a0e1505d4898f09acdc897769c0cc3de9
         | 3 => 0x1d2f1a023554fc02a1f610b14a90c06f784d7f
         | 4 => 0x28ff72c1caca0c7fc860a82e4f0f82ba9811
         | 5 => 0x36c89bec0b2b72ba6ef656f6dfb83d720f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xc10f23cf1a3c87656ce2047f99ca63d062e09704b7b
         | 1 => 0x14313d819bc1d146f8abbaffc8aede3d2765d70388
         | 2 => 0x1f089298712379feccab6943aa185609de742aa8
         | 3 => 0x2ca24ad539a123dc37290e0c26bcbadac47fc2
         | 4 => 0x3cd71e255b9358dd48724b860ed20538f756
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x17a8440545b45933c56a56ebaead8895d49494
         | 3 => 0x2f3783b28b967c05d3f43250dbcc18bd9e47b
         | 4 => 0x1ca3ea2615bb52ab474c513e17f72b76319b
         | 5 => 0x920c03d5bab58648586248735a07b0a8aa
         | 6 => 0x1e5151e93dc3d4c70d7fdd30557c873a7
         | 7 => 0x49ce144a42b9f2eb7e4e7b5196056a8
         | 8 => 0x911b4d0f99fc0e71b0bb43c2de3d3
         | 9 => 0xf5c3ba0158018d20a3a54f7862a
         | 10 => 0x175e68394f4e736c9e1270b19e
         | 11 => 0x20d5d23f6839a13762439482
         | 12 => 0x2b6da2ac4cce0170e98ae2
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x216b656c204678f535ca23890d8e662e8e1b9fbe70
         | 1 => 0x8799d6264b73f0c18c23f1f730a5466136a8fdb8c
         | 2 => 0x42d58cf8cd37b46f09a47b9c36b048f794843705
         | 3 => 0x1045c9e8a2a4e4a3651805339eb2ff58f7cfd9b
         | 4 => 0x2d0f44d6c6622d8cf5545c1860219bd887c1d
         | 5 => 0x63d4f9ead89fdce14615046b139c8f14a78
         | 6 => 0xbb316dbd7186ff232f8146cb1d9c7dbfb
         | 7 => 0x13566dee59160b888414477992ca30ce
         | 8 => 0x1d0b9d671b783545cac7a13c22c465
         | 9 => 0x288aa886febefc77e6cf3a9a8468
         | 10 => 0x3573e7dc5b2d60457f6a4c22be
         | 11 => 0x43602e6efdaa1fdf89c0e0b4
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1b654547e9e3fa9ad5e749d02fed07dcae61f2b104c9
         | 1 => 0x90cbe21d395523e1a8415bd4c77ede980e40355753
         | 2 => 0x1d5e17f2825a0a332c31e7af53e859c4e48569ace
         | 3 => 0x47ab30a72b89e124077427b934b51fdd5b6fba3
         | 4 => 0x9151dff55a0019ae96078dc7759c2a81eab45
         | 5 => 0x1016f1c5d1fcca4ba9a571bf46cdad436072
         | 6 => 0x19ae1ae58f07554530921960f4847dad5d
         | 7 => 0x25c2661770fc3c1bbcf2c75a98773151
         | 8 => 0x3406759ae7418fa09b3209022e8f59
         | 9 => 0x440db6a36b1cbb2480ebac0fe9b6
         | 10 => 0x555f5230c02b5958444b66b174
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xb54c6db54f0f03e61e3bbf2f7030af7bff204911bd3c
         | 1 => 0x23fd67e23df5107e55bc8edf6c7ac9fa38c5c15b6f4
         | 2 => 0x56494df43f97863a4853c15f3d654f44f9e28afce
         | 3 => 0xacc35083979c89a948a16387e7d9fd9b56b5c68
         | 4 => 0x1302b14456aaf6294ae6d828b3d3c7ee7fed8d
         | 5 => 0x1e51d566655adb0d3e6461c96e1b3d1e17b3
         | 6 => 0x2cb442af87340f3775c063d52650b617c9
         | 7 => 0x3de0d0c19d0304cb22981db5b9a0341e
         | 8 => 0x51613520d0fe0f9977423033402ab2
         | 9 => 0x66a8ccad554b1b174c8e9d90f314
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x24d1bb383f54e7af1c6677633b9a90f7654c7b0dd55af
         | 1 => 0x5b9a61a451018365b5533c41c857736ebd7dbbf04c7
         | 2 => 0xbb5d3993920029bbdd0eadf709017390ca1936888
         | 3 => 0x14f14c53fef4b0b461042db0af936d43c69a6536
         | 4 => 0x21e0311fb7f8323b05a220579328f6f4040940
         | 5 => 0x329f19501a7bc0e8e433b64d7a1181520476
         | 6 => 0x46f4cbac03a199d57df0951d7b00999e9d
         | 7 => 0x5e673d4d1ce49b9805890220a9643b0b
         | 8 => 0x7856287be1d3212cd2248b2373e5df
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x596eea36296abc35993597fe3089cedd8e58c5d165ec5
         | 1 => 0xbf880f0cf141fe172c6038c0d6dcb531c01563e4e7d
         | 2 => 0x1612c3e8fd4713f1008a38897f76911eb1dccb39cb
         | 3 => 0x248d3475cc8bc1d8f87e7574694c01b980abfd25
         | 4 => 0x37b72a4911f864617853bd412829ad477fd51e
         | 5 => 0x4f77f6e9c3ed0fc46953b2e4616ee6c5eee1
         | 6 => 0x6b5d24231cdac239a6b3cce56228af1537
         | 7 => 0x8ab70e042cbc6f0d8b93c7d26f4aecd0
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xba312a853a460dc57ec6cc1f563ff259aeed6fed7a3bc
         | 1 => 0x1670df063e3aea520cab25f113f78916b4c9dcb9bc80
         | 2 => 0x265d530a0386d782875a976cbdcf3a96779af53a0e
         | 3 => 0x3bf7c6726fb57882bbe97d7550a123918182a769
         | 4 => 0x575c89373be3b0c97c19b971a5a821202b0b31
         | 5 => 0x7832b7c40c198cc1b33631b76fc72a358cf1
         | 6 => 0x9dc5c3a7300849b488b7cce65accc5b87a
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1605ca3e56c095081f75623987bb72fc507ac9427fd913
         | 1 => 0x273ca4173b7128fee9dfd9ab00b497f38023d19ad67a
         | 2 => 0x3f3ed825d908fb2726e1b5a23d32f5077b3a6b282e
         | 3 => 0x5e7150a8669e342c5cee807ceddd8d6aa3fe43ba
         | 4 => 0x84acab9c5ccf4710e5a398646c7c91d1bb5833
         | 5 => 0xb149cd14cbde270b2ca935077ea19d9a8e1c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x270bffb96f2b175014603b4c65d1ae8cf4712b4eb05fae
         | 1 => 0x41580f0382ef16d2f41dd18bae2311ed977b24cf6042
         | 2 => 0x646d6e567e51944d66610ffa3267cc9c2fe44ecbf7
         | 3 => 0x9070e18bfed0ff2c61af8f9bc7acc00d71c73b19
         | 4 => 0xc4e35293c950640ccbe6fcd8ec19a49f8118a2
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x4c90e4e585516d6250fe6748f815ca342036cd4a
         | 3 => 0x98d100b5b8e022536fe46c675de38f6425dd1a3
         | 4 => 0x5cb1cd7ba4542cfbef9b1ec85850a6ca8807dc
         | 5 => 0x1d8afcb1aca4ec3d988bfce0aded3a5320635
         | 6 => 0x62200802de552b9b1521f14b49e58862622
         | 7 => 0xeee0512f363eae188c537b70533bf838f
         | 8 => 0x1d5a6c2b10fac5e5775cc828e97de739
         | 9 => 0x31b70a2c1190f75f0020108549c3b0
         | 10 => 0x4ba290ddc352ceaf78af1a9b5470
         | 11 => 0x6a46056aca32f3423771f551d5
         | 12 => 0x8c8ec4b1677da656ac4c3929
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x6c2931e72f8878643256c8ab9f2681614bc0333c33bd
         | 1 => 0x1b6de8405cd1bd2727ec7b4555cb497a4824058a01e7
         | 2 => 0xd84f0f2d9f669f59bcf712220bfbf81ee9ae1bee0a
         | 3 => 0x34aab6c4384d724cf5d7a02d20b6415e084e86ac4
         | 4 => 0x91d695ab166b34e8ac8e5821b9c623e4fa3243d
         | 5 => 0x1431d2606d907d5c4591a02fabd786943ceed0
         | 6 => 0x25dddfcb89673db26bf33fabfa1bb3b3f337
         | 7 => 0x3e9686c9ebbe8ce366301f3d2728db59b4
         | 8 => 0x5e0209bc5c76512d7683e0edecb79213
         | 9 => 0x83375e3a1637de1c3683e275748551
         | 10 => 0xad00df1c553bb305907f34a83217
         | 11 => 0xda108fd021f0ba708448c721ee
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x58aa4afeb9a831e88c2a7477f947523ca1ea50b7cf85b3
         | 1 => 0x1d4a23c0e1e12a66609bf7855e3402dc12430c36e7873
         | 2 => 0x5f0c8cb4e463e6cbbe8a4d1dae2be121c6804b5d5bf
         | 3 => 0xe7f5c0797a34d3b495f1a20b9d47d3dede6971bbb
         | 4 => 0x1d656b996a782c8f32fae582704d5fdb00b2bc95
         | 5 => 0x3413534d604a3dbeae0c085453df3c7c5bbbdc
         | 6 => 0x531db28910304fe448e2e16f0eeb10c2419d
         | 7 => 0x7a362c974657eaa77c22a261b3101bcff6
         | 8 => 0xa8624cd1521b48f0467dac54ba4b2c59
         | 9 => 0xdc429b2cbbb84ddd4f7d0e85662da0
         | 10 => 0x1144fec411a75ad00fb1c8e13cad3
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x24ac5a42af87896a190db341f031b70f84990966b3298c5
         | 1 => 0x747b6a9394b9f29920f378f14806a6ab2b8ba098e2dfa
         | 2 => 0x117452d8290024cc45b3a9f2fe6683f136bc306627e0
         | 3 => 0x22f28e2932820247319ac1d2f1e62b79be75deffac
         | 4 => 0x3d87765fdce8e311445d8cc49801cdaefa1f5d3c
         | 5 => 0x6221e140bf0f35b99bc18eed3135c097833dde
         | 6 => 0x90b0643c92ba5389bc35b0dc4d58fae1fe45
         | 7 => 0xc8462899487b566ce34449ff2beb3bcff7
         | 8 => 0x10764401cfe958f51e49c7d9345defaf7
         | 9 => 0x14c436848f8f44957724e00af394e2e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x772a883eeddb40df8d0e3e2e05406ee204a694550e038bd
         | 1 => 0x1287a2907e21ff8aeb0409091f916cf2536981eaf6436e
         | 2 => 0x25e6a8e88ebc4b3a5d9016177c14876b19cf38a9745f
         | 3 => 0x43c84548a62fc86c6b084b04bb53d4b1b6075ed45f
         | 4 => 0x6da4513ef831806050669d6a59a9f23e44ecd175
         | 5 => 0xa3d74dda1468eac906cce234b423c867596942
         | 6 => 0xe5a7f635b952feae92e34d65153380c610cd
         | 7 => 0x1318b3523f1e17172a250f0e6dfaae689e9
         | 8 => 0x1857a370016b7080b8a2ca1914b5257e4
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x121742635a3c4948bb664e4a54d5c5ef141368c0a1c82f5e
         | 1 => 0x26be700ec30b62ccb69df89b1213f549a061da29da5931
         | 2 => 0x47711e56e73e90859be9636656d3ccae6fdbf330f448
         | 3 => 0x764d63aa34bc66849d37ab201d21f0777b5856daa5
         | 4 => 0xb45404e2e98a79c00157dde52594960edd66dfd9
         | 5 => 0x101351026bc4aa682e2448882ee16aea13c42b1
         | 6 => 0x15b7df76a40780ce5df254c73812c5ec66bc1
         | 7 => 0x1c0f6254562b43f92b908401a99d4fa881c
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x25a9e893d6d17b32134d2ee4ac3814e8a9f2e5009c32ccf7
         | 1 => 0x48a1a7b0e158461ff7523c04c7df41361236bf4f548e05
         | 2 => 0x7c2b8082b63b53837b635bd8f75de50f417eddaf18de
         | 3 => 0xc2175e62adc506ac4e57e2fe9d04e663c1499d15b3
         | 4 => 0x11ac0d4b59d2e8d1f1fe132b53b0610458ea31ae7
         | 5 => 0x18508189ee8830ff60f25236221d8ba3d49d50f
         | 6 => 0x1fea4a7574d53ab9d04cc706fc1ef2a6752b7
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x4747084d9d79bfaa274cc30714ecf5161dfed9b6de7f864f
         | 1 => 0x7efe38536a9041fc8a8b1d9c8bedb230357fd8025d3188
         | 2 => 0xccb307c9dd098075eb13652b41e6d72bd54c1e8d82f4
         | 3 => 0x131ac07d2cc0d812685da85c025e7dd5ce325e55ebb
         | 4 => 0x1ad69a7a5b4f737536f669cb39a95be6b1227b743
         | 5 => 0x23dcee6caf287f61bea3b226d24c00a97ae5be8
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x7e60b6c942dea86bab27367c3297f5191640f3edc303a31f
         | 1 => 0xd37dafa834c7d09ed88998dda8dd1eafe14798c7cc8be7
         | 2 => 0x1450acd03937fbd69f2095a92dbd600cf40fca77c119b
         | 3 => 0x1d37ef40c4a7e546ad34c3d12b25a37e5530d427f44
         | 4 => 0x27d3eaaae69c920dfe5345278eed46f6f39b6152a
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xf7bc6467b3d04f03da9bfc2214475ed77895fe1700
         | 3 => 0x1ee9e04701a1eac29077f2813340d94ea77c8dd0d8
         | 4 => 0x12c07b55771aeba724e4a78372f203428960e40ed
         | 5 => 0x5f9ceda0592e57192c660876be2289d079dc5a4
         | 6 => 0x13d82a9b3c00b2d4f5e8f2d9cde31174faacfd
         | 7 => 0x304ba8d4a44c918bf81bff477dea4df1b3ab
         | 8 => 0x5eeb9c49a7096259061243fba4bf0cb496
         | 9 => 0xa0b404d418fe84e7c8189c70e8c6cf31
         | 10 => 0xf463f4dc5e583fb034cfbcdd50c299
         | 11 => 0x1573f073c8bb8060279136c1d2351
         | 12 => 0x1c5c9964b21fa3d09fd45bbfd56
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x15df8995da528c27db5854b4a7eb3f155fdd263e8a6d06b
         | 1 => 0x58c5ad1d9aac05d47c5712cda991ef9704db44ac354b64
         | 2 => 0x2bc25d2dba8447b988896847bf755b1910ed75b491d1b
         | 3 => 0xaa74fa0f8da8a8cca3a860fffb86dc3aac9fa60f1f5
         | 4 => 0x1d7ed2cb551359f3cb01fae62c8207702ea3356723
         | 5 => 0x415588793aefb29d7dfa50390b891e3100e034bf
         | 6 => 0x7a792c0b28ff0302646ef0814db15272dc3cd5
         | 7 => 0xca5da4a131344a5ab2f97cbaa52616b2a4be
         | 8 => 0x12fd9acd855a9b70d38e1afb71aaba68f17
         | 9 => 0x1a7f53ac89663bb18c5ba50a523caf5b4
         | 10 => 0x22ec20fe261390ea74b5dfca821ca47
         | 11 => 0x2c005156570f02015e15f6fd1699c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x11ef65ac5db03b64b20053b72198c604d6ffdedd58d7d7f49
         | 1 => 0x5ecdc9442941bcbb138bec9b842e23a84a6d68b852234f7
         | 2 => 0x133a0d946ec9178ec83d9df1a87f6dfdbee8507ae4cdda
         | 3 => 0x2ee9e8d188cde0760b53df08649831b0e838841ea7f2
         | 4 => 0x5f1aca335878f9e7d364878cf255f3399890d6756e
         | 5 => 0xa86f319c0ff91b6d9ef2f3393a838c1c12daa7e3
         | 6 => 0x10cc0c51108929b21b052d2f970751b560bfb02
         | 7 => 0x18b0a083a7215dd23d04f77769eebd7be7192
         | 8 => 0x2201955f0ea0325e6000798834144d1edf6
         | 9 => 0x2c777daf7371a9de1cbd461687dbae466
         | 10 => 0x37c306e280a2780b413ef62df0bd39e
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x76b37fc8fdaf3e1194c4610662447d41d6f024d70d9fcacf2
         | 1 => 0x17901278c8556d8f5ebcb48a32ba4c9074be65c6cf3bb05f
         | 2 => 0x387c11325b1bf5f0b0cd43f37eef54af62695a41cd9257
         | 3 => 0x71125701a267939fd8bb550526bfc5cbd0a1cc751cc2
         | 4 => 0xc706f63c16dd7cb1f630a875e36c5533e55fcea928
         | 5 => 0x13d56a613447a4c63f516fb58b8eb2d025d84fffa
         | 6 => 0x1d3bfc499197e11bfc76ac132781cc8df5e24e4
         | 7 => 0x2873aefd873cf550f89442f0a399be9f43a58
         | 8 => 0x352e99500d54a2bd645dfbea0b7cca541ad
         | 9 => 0x43105639e079b3f1f9151cfb0b818c6cc
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x181b23f6d55bd98e72506580da42fd8a360c979e6b4537927e
         | 1 => 0x3bf7c12b047786df555032efcc6e2055f6a71eb9d07c1bc8
         | 2 => 0x7aa300ffc81ca2380567b65d0c925a98937f6381304a04
         | 3 => 0xdb4648081ba01171d56b1ca547f7934b43f5d3ec8276
         | 4 => 0x16298c8b89e3ffc77b26a5880f56019adc6adaf15ac
         | 5 => 0x211bb03fdc72e0e2821b972068d85ef79beadd93b
         | 6 => 0x2e64a465c2fb7f4e5873ce995b4cba85d05f754
         | 7 => 0x3db3e1fe2762795101b1c1cfc6ecdc54d48a3
         | 8 => 0x4ea001243c564139c7b51c5c60adb0526ca
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x3a8ca13ac78008b4064183010bd61b76835fc0297277db3923
         | 1 => 0x7d5f722bddcff78b9ad8a54fec3416104cbd1efcf43f19f0
         | 2 => 0xe7228297094b7104db23fe3908aaf54802554d03b33f4a
         | 3 => 0x17ea61aafeeb81bfd1421aa94024e02af9dde53eb1902
         | 4 => 0x2471ca2d6a5fa0f727493c6f01ecf59e7e03fd51f29
         | 5 => 0x33f75bd9a1c637cffb47af26f84cb6aed710b697f
         | 6 => 0x462f5411ff23c5d0a876074d20e4a6fddd182de
         | 7 => 0x5aa606ae0003f16f1b2bc917233a6aa31e199
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x79e264ec2883197362f3d369ddb288797ffde711b25e467be1
         | 1 => 0xeb00f9bc1965d20866f526374b75754b73c5ed853a2dc09a
         | 2 => 0x191abd45370acfb057bba5fc2020cba5ff7bb9fb0b6b455
         | 3 => 0x273b20591d3a1aa601cac1ff62337342922fd0705fe80
         | 4 => 0x3922b840aa69da1710c5ab6b9de6ae24dbc03006abd
         | 5 => 0x4e9645e5ab7d03eba2096e03abf40a6a6475c40e4
         | 6 => 0x671ea370b968b329f363a8e04f3918783e10d90
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xe6a3c6dfae9802ea692da400335e6e1ff2666c2355628ff238
         | 1 => 0x19ad830f333be7fdd83172b525272c5ba167cacc9b0656c6d
         | 2 => 0x29614d30a08e80a0528843f8f8c0a448560a9f580a8f1eb
         | 3 => 0x3dc673596589fc725bb3789fc1087b65f951a020fbcba
         | 4 => 0x56c1dd870ff19e57b2315a6c49f4df776eec46c1cb1
         | 5 => 0x73e4e49fa89778d904fd688bbfca14c2c98517b8b
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x198e3b228e7f22fd599a45b54f4a4597e183d9df40cbf992245
         | 1 => 0x2ac1fb1bfef98125c887b0023227d388166b7e310e5ce586a
         | 2 => 0x41b2c50837208bca7039c566588c84e593ace3b20cfa5fb
         | 3 => 0x5e7712b49e38c5ad9cb2180be5c29ff64b14455678c92
         | 4 => 0x80ba146a76a1abb1e9c8ea32c8b7e036e3952ba2ede
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x320f17ac81c2a16162a238dc7940ad6ed3666ecda5ecf
         | 3 => 0x643652e9ede92dcd245d97392ef5bac50a9927d8105b
         | 4 => 0x3c9cd8daebb57d42b66195acfb9dc903676d9f8b6fa
         | 5 => 0x1338cd121287280cb82b31860e0578f54da64b236c
         | 6 => 0x3f7cad5b6cf55a579ac2ec280430a25948804755
         | 7 => 0x99a9e9cfc56e702f3ffe0589bcdcea7454a6b3
         | 8 => 0x12c84ef22c71df04395edc6bea0c6313087af
         | 9 => 0x1fa989ecb3d317e62382cddacd1ce566a30
         | 10 => 0x2ff872c42f3559864d539918baba500d2
         | 11 => 0x432795f33052dfb578c8f34ef88f713
         | 12 => 0x5886c811c6d85fb3bbe85fe16d012
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x469697740a5dfe7afa2fbecadee31ec4b4ec49455ffb48387
         | 1 => 0x11f9333ffa7bb3ed7335789da22c890b7e5ae8bd84ddbaf46
         | 2 => 0x8d9a43f1fccdc3ede4003237c4d34ec059b8e2d1edb62bc
         | 3 => 0x224e5d63213d31490f0fb13d962108197ddacb9034784c
         | 4 => 0x5e8196543280d0bfee483f6a3bd7c308f6514a4884ae
         | 5 => 0xd0596ea334831d38293f140fd3422563f36f6ada44
         | 6 => 0x184d1fff1a43a0086e6eebe1e20d9ec90d07063af
         | 7 => 0x27fd12c174f701f97f05ac2b8200c8d05a66437
         | 8 => 0x3bd1d4cda1ac9da9f264daba671ca7e577246
         | 9 => 0x533019351e06588d6aa03156bd1d8232641
         | 10 => 0x6d4fabc40678084ae50ffba71e309605a
         | 11 => 0x895c2e5fcaade53e90c4799ec4e2b57
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x3a1c9aaee98ffb6c86828e9ac216bceb6bf6342f248882800f4
         | 1 => 0x132b90cd029639128a794eaca5d25bbb0a743ef1bc40683201
         | 2 => 0x3ded0380942b64618dcde35ce4e12ff3ac1b6d2906ef0686
         | 3 => 0x9659e6e96624f077ef9f40b98048aeb0c98c3f58026646
         | 4 => 0x12f6230cad6320a07a47070694fe3357f1f4433a5bd66
         | 5 => 0x21704642653596d0978de72458cff6ef99a9dad9824
         | 6 => 0x35253369e64725f8ac5db5237e1855f67f2d4b66b
         | 7 => 0x4dd68b194355ea15913d2b26a7425d2a73c9958
         | 8 => 0x6adbeadb291a62b7ce3c6ca390acefdecbe9b
         | 9 => 0x8b51038cce0cb2bb1c311df3d0181c6a442
         | 10 => 0xae3c4ab7517dd01c829d89c7280d14b7b
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1802cf3395a83af087537c15efab9e785204d66899c6724965c2
         | 1 => 0x4bf8cdbc96c27c95268565e7c7a6f5da938f76ac4715b18e89
         | 2 => 0xb54132d6a738a169a02b1a42768f8384d823eb267475b304
         | 3 => 0x16927f93201138223f82a9687dabb98fdf76f8e708d688b
         | 4 => 0x278fdb3f2333ba2207f70b794546af0bf631671cf1c39
         | 5 => 0x3ed52f716165686831743c23d35240aab1d24e0a8e2
         | 6 => 0x5c48142a0c6130518ec7c7094201f686405499b6b
         | 7 => 0x7f458c4a25b8e51b97abf0e91aa3687af6ec70d
         | 8 => 0xa6d26df56b21fd2c044c8645955cb6df8f5a9
         | 9 => 0xd1ca7bc2e45f2a41c5cf4322c5e2c9bf1d1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x4dcfb6cdb781b78f4c888586e3fcde0c9610120fb9dd615cd85f
         | 1 => 0xc0be3e8dc75e8a6d75a75f8c07d25a61a2e0ddeb96ee89acaa
         | 2 => 0x1885d122b22f73ef6b2aa74612f2ea74a22a0f7d8eb46dc00
         | 3 => 0x2ba814f5317ca3a0a2608bd50d528e18e87e8c5522d1f68
         | 4 => 0x4651572ef81e21573065785062eee7714910f32233f93
         | 5 => 0x68a9ff533fe7c526950279143189af4fd66098b7e7f
         | 6 => 0x922ba6954e02fd1ef3a95bb7537a8078d8b46f28a
         | 7 => 0xc1cf42f853462b7c96dcb19d9f06331f56cc767
         | 8 => 0xf644f29c4d0ed286cf8816e5169954ba884b9
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xbc7961719f7e463b45c8ffe91f8490a0ef7dafa55d000ea8205d
         | 1 => 0x191d947d7da31a6aa1d5c4fb19dfd91212b64f07bb1a7ba146c
         | 2 => 0x2e19d60005908475903c96ecc34700a7f71ec222410972a28
         | 3 => 0x4c028e76935a4705fd5024a5b2531b885d5c16e5d03073d
         | 4 => 0x736596257bc1ad35bfb459b4840cff6759b42181b2311
         | 5 => 0xa3fab99e9f3b61b92ad654b5e0a364888fdfaf5b2e2
         | 6 => 0xdcc519407f92c50e4d78147c02a25a6d41a2dc1a1
         | 7 => 0x11c506ad6aed9c9626a3cb5dbc25ff0620ba65d5
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x187583d057361d7ae4294c9a1b09cdbaad4aa69b04ea257890284
         | 1 => 0x2ef6032c09d26aacf6e8c3ab438772007bc521f2c0f62d368f2
         | 2 => 0x4fef36bcbe01fa15a5e29b290499119abe71b5962a7cfd0a5
         | 3 => 0x7c6eedcf648109713d24d9b3eab22a8c1c3f18ed2a20c8a
         | 4 => 0xb4951ad3fa38af987b9e93cd223de070018de111cefbc
         | 5 => 0xf793092b34515f44a3799596f8a51ba59e464fdf080
         | 6 => 0x143e3d1833c5db2f31ca7edcbcd0da8fbad58d96c5
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2e2c2a270e068859ae3f41d08e916e49036c2c8e2bf211d71c915
         | 1 => 0x51e9fa4715d3aefff29496b3a85a3e31c2bf76a13cfaef6cbf6
         | 2 => 0x837ca49027f946bbaeb96eed02932eb5e1b2d17dfed01b78c
         | 3 => 0xc393b321ebc2bf2ab545ab7482cbabb37c106d6e71ae476
         | 4 => 0x111bf3fa2a99bd03debb4ec139be804d39c7c77e6258ff
         | 5 => 0x16c8df264271e8573fbfaf90db172374c561c61ca8ff
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x51ac7bca7fc38616b6aef207b3ba9c717c1c7af95eda8513dad8a
         | 1 => 0x881db79ba9d626382edc544b338fc36b00b602093caffcbb295
         | 2 => 0xd05d32b771cb8723a16f0feb6473d5f37ffad51612a7b7dde
         | 3 => 0x12a8f6c7556b65122a41127d47c7c5ebc613ed170e3e1c22
         | 4 => 0x1958c0289921bc4dd84d2f715be0d406738ed0f7c39a02
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x9b976a8cf2bc5e855c5ea45e28338be17ccb5b75c8ddf09
         | 3 => 0x13a0a8b62ba452e96751f8b1b4ddb4ee6af0aeb156668ae
         | 4 => 0xbb7c04ad31be0aef5662332ed5f7bcbeb078ea485c3d0
         | 5 => 0x3ad50bdb1933a7662b3238cfe3aa64639bbd93fb4a5b
         | 6 => 0xc0b538a196a5ed99089a78f7318be505182c944e1b
         | 7 => 0x1cf425c25a142a8f9debc3740c3bd97419d9363c9
         | 8 => 0x384c86f99c20b723d01028915692f493569665d
         | 9 => 0x5e6ea1e636e9e6178bb48e3a6c8a35e59763b
         | 10 => 0x8e70fc7d60aebde198fd4848e2fef7f4f36
         | 11 => 0xc69e50f2ee5a4672f1d0841d5341d431b
         | 12 => 0x104e3c0b1866d59e95868027a6060f91
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xfb1774df10aede22b22929676065d67bfa37415821b1f751028
         | 1 => 0x3a96de327f2f5ae74efb2c45ed93f7b26d581bb898e7bef241d
         | 2 => 0x1bbc997d992c917925437d895d3282798279575d26e36baf28
         | 3 => 0x69d504e906e2026980749e6bc9f94b50976b3aec2b652c6a
         | 4 => 0x1209238a32672d9a2aef53c5e3ac3515d0447e54e7e29c9
         | 5 => 0x277453ad3113eb2c3aeb21379c55b44f304a68c7b26f2
         | 6 => 0x492a7e590d14b9fa4ba84e697bb2c86d7106ffc4fcd
         | 7 => 0x77c0b8b6affc5f52cbec02af7722067ff666b3ced
         | 8 => 0xb24d821a7d0cd5fd83d9b00b06f04828d9aa605
         | 9 => 0xf6ec2f2c1743d87a1908757057b97c5f28f56
         | 10 => 0x1433dae92c77dab24f1bce88c408faac06d6
         | 11 => 0x194c8d3f16943d6a4310ecab49274a5c4d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xbe13d91ac9393c88f103cbb010f0ffedaccfc8602767bc90a5011
         | 1 => 0x3c5230c6890eb7a238f38a57e6a291ee05783e11eb81c00ad6ef
         | 2 => 0xbf70b4bda87ea78aad3247ce3cb6c955ea695ff5862330dab4
         | 3 => 0x1cba1eb81f9e55a3ce486bc3688d2110b90877d5e47327121
         | 4 => 0x397ea5efac14eda6691d621d2d15f998118775ccc230070
         | 5 => 0x64bd0e487830a25c73effab03729ad76e4a9bc6c331cb
         | 6 => 0x9f3e9afa6487066a8ec87a064a5cf5866045ae238bd
         | 7 => 0xe82499a216e14b092448d5710cabceb320b348fb1
         | 8 => 0x13d5ed1eb8cf8b78e611cd9083e38f7320de7cda
         | 9 => 0x19c372759650974bfd3aabb9b19caf74ef420f
         | 10 => 0x201c41a56acb9396518d9efdddd712fa78ee
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x4b8d301caeb6bb5c666224037de2c466d2ad82327233b5d706c584
         | 1 => 0xead03962eb632d5351c0d17b19981741fd8e5887f4492928354d
         | 2 => 0x22a24308996b554d08496b26be43d798e7510fa9fc9c28e1d52
         | 3 => 0x4475ffcedb8f94563a50a1aa396325d583b2f895a1174bc63
         | 4 => 0x773b899816ab7c2c8535c9767d8ef2cf56916e237919027
         | 5 => 0xbc5d85fc8c362de64013316a6fbad260a22fd2531c209
         | 6 => 0x11360d9ad66b185a7a8a339cd9fb0411257ace45589e
         | 7 => 0x17a3cf8e7b50a6516e5b700de671d32b8d382dc871
         | 8 => 0x1edf069b63594a3fc194612432e56133f4923e80
         | 9 => 0x26b0d8029da0024e8d79afb119d4a301194ea8
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xf0db56be9bf84b119dae67b2d9582a1327f395ff45828ca3b59c55
         | 1 => 0x24deb8a55796f3c432cf325a14e33712bec1b4811fd6126f50384
         | 2 => 0x4a746ac347c77e36b05f68e955fd92a812224cdc0de7771edd3
         | 3 => 0x83b50383fbe75e81617c38fe576eaad501d0b4284e5d5d3f6
         | 4 => 0xd3040bd7d62d3161c827a7ec5138fa6e9396ad835dc4c21
         | 5 => 0x138a3fe84787e0db6230413df208281a4f716f68822304
         | 6 => 0x1b2d608005fa3d2aa7cbb7019243ae7b1e86ddecf2c0
         | 7 => 0x23e6a69934a38424c5c9c32c21558a64b624d1c5b1
         | 8 => 0x2d769144112b312baf12db51df2b1aa5090e156a
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x2420c96f0a9a9676781bda4e759dc0495e81d9e8d44ca51eb0f4613
         | 1 => 0x4c629b7351f3e983ec445b2d3240f5a14273af75d3bc65fc0fc96
         | 2 => 0x8b4b7ea188f7d42003ab68f3b33b926ea7f6cd6087f12b04214
         | 3 => 0xe46b77b5bf611d1a4171a6cb8fcb08af6ea037a07f8e9e730
         | 4 => 0x159289532302c4e4650114d32c255e95fb9a62520a359d71
         | 5 => 0x1e86f5f7a519eca2d4956ca7f22583413a6db78496c769
         | 6 => 0x28f1fb71c40a70e1056a7eb913a8c2877388b0cfc8d4
         | 7 => 0x348c8967f0693805be2b71920de3520dfb4416924a
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x4a8d71966f63fcd4324643f8dc36425de2e5a0257b622fb50338192
         | 1 => 0x8e2a2588d6cf1b29b7e60b2da84aee377eab6deef1d0234662e9f
         | 2 => 0xf0a052dcaebca76bdf54834a8c0b42dffd4c42ad1c2708388a1
         | 3 => 0x174c637a0c9c35373b693c6660e431dc881bded37bcf291efe
         | 4 => 0x21aaec18e55a46802ae8484af890c3bd01f43eed4a9543dc
         | 5 => 0x2dfb10f96875236b41cb38151794b50ad525a21d65d0d8
         | 6 => 0x3bf194ce8a3535434f4b533c83e714ff7247c609c287
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x8c154381b40e6de8ef049639b0d2af3ef25d8204ebf42534b971de5
         | 1 => 0xf710d13ad9b56a060bc5fcc37549d80a41838855a2aec69d39bf2
         | 2 => 0x18a9a5bd35677c0ead80108c033fd336bb479d1a47dd63528b40
         | 3 => 0x2485d654ecdbc8030b06e61cf06813b5e160038f51791efbb5
         | 4 => 0x32eb5e3e8fc5795d1fbbf82de4f7cd93acb041adaa425d8b
         | 5 => 0x43913d9aae42c452b13d108ba4758c77fdf0b450554778
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xf6dcc5a68dbe41623fae7da1ffcfe796c7889af978b97d1c5c532d1
         | 1 => 0x199480245f73be7d2f0f563c67ee6ea934951f3214124ac956782c
         | 2 => 0x26fabc1271cbdc215dabd5a3003da8c4d91bdc28da5318d3a082
         | 3 => 0x37a03c650351b5370f045bd054068fc70b8f6e4b6c15d5a81b
         | 4 => 0x4b47dd667ca9ffe6beca900ce748c5cbea39d5c70e68f6f6
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1f18488b2caa76b4b5f2f1eb4f1be69d82ce6c1ab0659da3c6
         | 3 => 0x3b1ff93140563d4b22427b36144a5c88c1fbc3bfceed8abe0
         | 4 => 0x22488df6838a73e6299f822e25e45348c9f9845cffd460ee
         | 5 => 0xa867514e210e673810186e501115b4c1e8cc08b52aa284
         | 6 => 0x21c4b131959a14de3970239541077bae130c667e9c90d
         | 7 => 0x4f9a0595f1ccbb265d72a054c006f6e6d04bb57973f
         | 8 => 0x980a455c4c3331b59c12d485fc04c5e0810d352a7
         | 9 => 0xfaeedb7f67556aa950a313eb454024e9c4e7791
         | 10 => 0x174fdb7c576e0adccf618ee0030903d7f6436b
         | 11 => 0x20127e300d067f9a579f5defc48a10992b44
         | 12 => 0x299bf2a7bc242e4fee7c3f84566a933e9a
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x32170b27bbd16c5b7948fcb7de067430b12bd25e47f696b9e2a902
         | 1 => 0xb2dcb24827b72d2f371f1d837c70fe2af155f20a3e6f159e750ef
         | 2 => 0x519c83e6cda9a9b4120203eaf4101b31ac0e6ba1486ed3427baf
         | 3 => 0x1302e8430be8821bc04cc31f7411e8a5a982e977eb362209db3
         | 4 => 0x32dc2a96416f7b6c884dbc6085e5266af8938638caa272e50
         | 5 => 0x6d5dae1fed5fedde561ecfe303a6a587bf01121a222bb6d
         | 6 => 0xc792905037e8fe5721b5c4b9dd996c2eb2bc222fe2a5b
         | 7 => 0x141c06d9b26a14dac06dbe5b0ed8b94a6ea4b31186b6
         | 8 => 0x1d85bd62760900af101fd5cee39a070dda32928537
         | 9 => 0x285995c7bcdcd34e2f92f452e49cc135d90bb31d
         | 10 => 0x342cf8343c01b87c2635c1bae178f9f2b0643a
         | 11 => 0x4096aeda09c75d03d1d8062b27b31e47e42d
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x24207dc26527cfe06e2570445cb4ad2c97e286a328152f5e25b1a0d1
         | 1 => 0xb182da4a77fe1bb765cb8509f07d6142bed65d5ae4421a319f56a9
         | 2 => 0x226a282b12cc6ad28fe1c4e75e463a7e12d75f152323cada80463
         | 3 => 0x5111ff3e4362dd6b4cdc5267c4032c8d5bf0064d9ffa06d6004
         | 4 => 0x9f8f42d69a5172aaf735e69797fa3b327a15deb5a71ef0c3f
         | 5 => 0x1134ffb13136877171244fcbfd438a4bbafce6444c7e699d
         | 6 => 0x1acffa87bb5e133398049c534ce7dab5500cffdbfc4703
         | 7 => 0x268fa58f1d7b52ed4286eea3f039033123a466d27423
         | 8 => 0x340cb1635810702ed8308d64f84bc76c2b32dccaa3
         | 9 => 0x42cb7b260209f7b5a78121978277090dc8420473
         | 10 => 0x524eb1c0bc8240b4782e63d46f66aaa191365c
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xdfd5f4d4e7c4c4979c404f94f88749290ee323c1e90a50a64fd5fdab
         | 1 => 0x2a6ee5b0894e177e8112af136e44480c5d3101564f0ebc337b601b0
         | 2 => 0x62362935b1b28ea9862b79ce383962f7de7b4abb7a0250fbc989c
         | 3 => 0xbedea5e3aee81be3cab79f44dcfcefc4653d6a99cb0b1e769d8
         | 4 => 0x1475b632c2acae2914cdd615da1e7c6188c7492995405393f4
         | 5 => 0x1fdd8358a6ed617be5d930a9bf5323ede862ae86c48b5ae4
         | 6 => 0x2df6dd563a9310ae1add163b38d0b3645ca156b5a14de4
         | 7 => 0x3e563da9abf66fb008cbfa7492ec3677b17e5f4cb885
         | 8 => 0x506ea47986b1ee923bf6b7d891a8da090aa8202027
         | 9 => 0x63a969db00070f840ddf9aa7e8a6bfc18f0803e6
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2bdc1063b0d7a9bac80fee7004e1bb833ac1eab136a4f90bd271ceb42
         | 1 => 0x6940140e67b22c41b5e3f7fb42366b1a4a1c3a06371b4a921bc08d4
         | 2 => 0xd0dbd5a1c24b67bb1cb54d28d8ff485d153743a2d9803f697fa49
         | 3 => 0x16bb64a1bc74958d4877ba60694997bcfce132f92dbd3752754e
         | 4 => 0x23e621fe723ee728ad52dd91593e1e6202cb19d424a9a193cb
         | 5 => 0x34798f5cc898026feb2a1b5221147258cfd489e6fd49dbcb
         | 6 => 0x480f4403385da63a19a62515cdfd84857405dad7450d17
         | 7 => 0x5e0b8acd6b3a48ef468fa9f1fb91069acd6938144637
         | 8 => 0x75bb370441bd2dd66d3f59d506258b5fb160386094
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x67eda61b8b0bd6acb7e75cb5d5a116e07e3061d5895ef2b2d3d793e35
         | 1 => 0xd7c826419bd0802ee0ea9f7342d137e682654925a5d0f197161ce71
         | 2 => 0x18331b3a210d68f558ee3badf3f0e62433591174d61672ad616c54
         | 3 => 0x271a1ae23b6f7fd029f2ad49ac45401ab662435c21d3abbe4e7f
         | 4 => 0x3a4801a32314e01298457ec844afc91afdde9bcde0719a87e4
         | 5 => 0x516a9b0de78f2dc6d050c23480358930e36be12a2b666109
         | 6 => 0x6bdf92bce36a2c40b02ca7132f2ef0ca924aacece5be9c
         | 7 => 0x88d783807d07986d1530534dbb9b38531f58bca8df7f
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xd4324fbab0a2db2b52c7fce669713c1788e75a7c9ac7d4feaf93e7713
         | 1 => 0x18df68e0bc89dc8196b280bac9fd369b76f7c8541a0241781fba2925
         | 2 => 0x29774af0586c9bdaaad9947ef5aa5f9e948acd2467dfe78b6a6846
         | 3 => 0x3f57fc6473a469ef164893b6d05bf39b6f41aa3c37051380584b
         | 4 => 0x5a57642c9c0701fea3495af6cea211a14bf55ea495ce86543f
         | 5 => 0x79dbdfa17d69bd7d35fcdc7170d07e7a9707fb33f4a1f6e1
         | 6 => 0x9cffe3c2d4641cd5cdaf881a36451230e1d6b2e6d3527c
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x18b04dcfaa03a4ac45fd650b2de58a5e61e48901373ba165efd7f9fc9c
         | 1 => 0x2adf5d20790ea0699063b7ddd53ba1ba72c5a51a3c52dbfe06bd33fa
         | 2 => 0x437f404a291af882ec82db10e51c8b8b93f870b3af4b74f9b24788
         | 3 => 0x629f9586b41fb9ce7b5ae54e87f3129f51d9bb0a63c9030c78bd
         | 4 => 0x87c58fee7b2b9d61cd8f1998b519a90378fb56b592718f15a3
         | 5 => 0xb203a7dd2edf0dda62752a329c1477bb580ee9d4dda9ba46
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2b24a97e3f525aed682ba91131b3e17e531dfec546de7e6d19b30bd5d1
         | 1 => 0x467c82b9b62fc730b87b89a32d48b2e53799c93c757e8c52d09e125b
         | 2 => 0x69f1c6e8de8004c7af1ff762687cb26485ef4f62125c73a9c2910f
         | 3 => 0x954027d4156047c1a0adf6baf647d667dfc132a4c4dc3cd5f2c4
         | 4 => 0xc7892310688bd583441d1f087f8026f555133921fcdd5b59c2
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x71ff61fe14e324ce98e38d67703e663b0c434c5440cdc7f3260a
        | 3 => 0xaa37100c4c7a16bd739759cfd877dd13cbbd171781e4f3e87c8
        | 4 => 0x56d0b31cb65a1acdc01360bf2ae3adc0fa96ba3ea610289a90
        | 5 => 0x180a94d601b963e6f84f77cf05521246d1c65725343e7bcec
        | 6 => 0x46c5974eab2d0a6a2865ec920f28f4afc15dca4b32cec8a
        | 7 => 0x9c270af59ff1943165e8adc52b53c9158b9210d22407b
        | 8 => 0x11cb27bb696e9b3083979c58a758af29ca52f96b3bc6
        | 9 => 0x1c5c475d43202beeb18ced3d7b5d8d70e30e749df8
        | 10 => 0x28e97c5f458874b5c8ce8948ca0b4612d05ab5dc
        | 11 => 0x36ac1155207c46dde381d5726c948dd58729aa
        | 12 => 0x44cd40a51ad2c08ed1e4ab2630d9445bf99c
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0x104dc8437953be999715dd6344cd63aafb3c5d47d356beb6fa63dc0fe
        | 1 => 0x2239e14313fadfe784c73acc9335e1b0ccbb6dfd88484241b811f915
        | 2 => 0xd3bee1e619b2d3a7b2269af0116699a8aaf13c3027847e262c077a
        | 3 => 0x2c3beda1bee3d8e76e7a9cd25f1ea58f6d711f41917ed4a41a8d9
        | 4 => 0x6d3dae7493b194e60dd6f59a8ebd2a298d25d18c667500eecf0
        | 5 => 0xdceda16d9402af6ec6f87e7626dd1d9eacbcad1e6fc3e58a6
        | 6 => 0x180456b37859ddeb42b6f8c039b9e8f3700fde9b31af116d
        | 7 => 0x254c522ee0cdfb86992014ccb7b7a5dd2e7a11b23b1b78
        | 8 => 0x3518acb2fe7fa114b66e3831790b3cf66df284ec9174
        | 9 => 0x4694d047f798ab4d8cc1141040ce341238c23d9102
        | 10 => 0x58cd2046d54bebe38de77843a67ecf8213b0437f
        | 11 => 0x6ad2c4fe3e40c868ce20f420648082ee6d013e
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x6c3fb52111ce3623616aa80797fbcc38a0fe60b0ef2892817f9bbbbf57
        | 1 => 0x1cc44d840d50ec5b59d9f535e28c0724d10d89dd5fcf2fc3757d186d7
        | 2 => 0x505674c5ac2feef7f07af3bfe6f1db3484415ebd65050121329d386
        | 3 => 0xaea53bde4e172cff652af3a4964d2d0d54a8375f77455f68e3965
        | 4 => 0x143bfa16c794729b56b702555ba7828a24bb46ba3e75a0d1b8e2
        | 5 => 0x215893c96f600091878ff12a8a5c6f285c1cbb343109663ba6
        | 6 => 0x32176395b86e4e9201ec870f8578dd9927d854ddff77c8a9
        | 7 => 0x45dea82ed2944929fde3e77ea6d7d6fa245611d5fba5bc
        | 8 => 0x5bc263c553bd165b70df833c4f530e51f93e58f917ea
        | 9 => 0x72aaf28a62ff9c7737f030caa9bfa4c846abc240b9
        | 10 => 0x897c3bc15541d04f4e51dcee2f4f942cab023621
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x255a4f2a3b11a60dedddee53695bbee34a3e7c8bbc7aa85a81d1b370c31
        | 1 => 0x657c45dec37d78b3dba867211710006d85a9434614eceb1fddf07e30f
        | 2 => 0xd7eede32a353a04f544a26842a3904cd648d0002d9147e3a9fff2ba
        | 3 => 0x189a456dc59bc8e6f816a293f35918c27dbc382f4588a04c8029c7
        | 4 => 0x28321b5c537589b5ee0dfc9f221c674dc77ce15611acd1c724d6
        | 5 => 0x3c418695cd36152dcff048dc8e6cc5d1db502b74d01fa3064d
        | 6 => 0x54363b32ce271701599586227cce8d29db1e021009ccfef6
        | 7 => 0x6f1374ec2106a7c8833ad918103ece22b78bbce662ad48
        | 8 => 0x8b9a6c4dc10e61d7cf9aac87a2027bfbd2cb71084433
        | 9 => 0xa875d98ada13629949394cfcc0f554900e41fda65f
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6caa2eaf77e3fb47778995fe32a7ade24ba4a1b7fbbf2106a96a2cd3a77
        | 1 => 0xee4b6e0f01a2b4a78e83351a5f0b31080955485677c653543bd687e7c
        | 2 => 0x1b8e937a3f7b5b5a0ff903a2c634fb6519cddcf747767754cc45b64e
        | 3 => 0x2d7c1ec764e0460da77b995a8824d4ce54abcc9dd428305e471113
        | 4 => 0x44ea37659d55677c5899f134822cf033f57567122a13c77fbaa8
        | 5 => 0x616974e4233f94727cb184e914013bc25bf8d7c13e37aaebcb
        | 6 => 0x81f82d907a781d045437a85a31dc22eb9ee6342bf3d94b3b
        | 7 => 0xa531bf305146b7a05f29c8ff59a0d5e233bf7795fca06e
        | 8 => 0xc9802ad5009a3831d4fd9aab3f89e0e321aaee4d25d1
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf3a13f8fa02dfffaec6dd157454b09a38eda606ae6c73ff18640a1bcbbb
        | 1 => 0x1d4c448b40de417c2ef5ca2aa0d83d4867a13bb8f87a091100dc28006f
        | 2 => 0x31870369056455bc560a4906fa8e9e97893fbc5e684da8bb5d0a2174
        | 3 => 0x4c6a8372a7d7122e8b26c336b7da3fc47c295a1f5803871bafbf16
        | 4 => 0x6dd0a77be2205087ce8bbc896d4e3ab5d54b4389ae2cc31ee8d2
        | 5 => 0x94cdef6b2d0ff6b6fbb9e66b8d0869029beb73f553dd5ed23f
        | 6 => 0xbfe1f59c26a1bdcdb3cd66756d78a7333f3cd00ea68736ee
        | 7 => 0xed33be72e1675635cb6236a9f50c0ea8f0f8e1ceba82b1
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1dc29b42fcffaa0ee40f919fef0b3decf0fb6da650f726c66f3db603b3a0
        | 1 => 0x3445d25ee2aeed4fb181a482a4c305cb77c1f38860ca8c3f846574c0ab
        | 2 => 0x52c0cf3937c6a3298d4c1c7a1947749c2d0e0777c54129e357f7f269
        | 3 => 0x79626ec2d2143475a8cc1e9b49d30095e8e497a42c117a76858f34
        | 4 => 0xa7838352ffda53069ed5dcf6d357900d12b1cd7a96c50e05d2e2
        | 5 => 0xdba2d8345002f1b3098619c98d8dd3bf2d9c034e327306e675
        | 6 => 0x113ab754bd145a10166d4f8587b77febf77b61fcae841555f
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x35719a51af39d0830528f32c628c28506ceb56c58124f5f67bb65171f911
        | 1 => 0x57a66c72f358d554755314ccbcc2fcec9d7c95df0bb80d3e680ccdc639
        | 2 => 0x83dc9dccd5762dbdd4497f32ea8da2f80404968ab288085c2c7ad636
        | 3 => 0xb9cc05281a8ab79204e09613d804d50422d221dff19afcbde7480a
        | 4 => 0xf8268f3814be1454455730dd3f3779d3f33529385d14ed5aa295
        | 5 => 0x13cb4548232b6b58436339512852a4853f128800b3a3940fc94
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5a994fbfcc5f20fa9fe54c35338da732c2ed62c98af0675a7c4a7c7465b2
        | 1 => 0x8cc00d15ff4c5c56616673081ecfbe62eb5bbb8c23de7203892d1aa938
        | 2 => 0xcb2af381d1a43833cf44e18dcbedb515ceeef725ba3ce407f8cda61f
        | 3 => 0x114eac912c7ea054831e6e73ecefa3cca415b1b6463b0467313a3fa
        | 4 => 0x167dbdd8f685b1cb8e803fdb78d6f704bb918512acc83f53cb569
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf12_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad12_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf12_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf12_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf12_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf12_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf12_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf12_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf12_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf12_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf12_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf12_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf12_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf12_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf12_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf12_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf12_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf12_32 8 15 16
def radBank12_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad12_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank12_32.get ((j * 9 + k) * 32 + m) else 0
def quota12_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,1519875,4450656236), (1,835715525,13351968708), (2,2754062,3410589), (3,731,5642)]
 | 1 => [(0,1519875,4450656236), (1,835715525,13351968708), (2,2754062,3410589), (3,731,5642)]
 | 2 => [(0,1519875,4450656236), (1,835715525,13351968708), (2,2754062,3410589), (3,731,5642)]
 | 3 => [(0,1519875,4450656236), (1,835715525,13351968708), (2,2754062,3410589), (3,731,5642)]
 | 4 => [(0,1778968475,146871655788), (1,33563680389,48957218596), (2,731,2418)]
 | 5 => [(0,1778968475,146871655788), (1,33563680389,48957218596), (2,731,2418)]
 | 6 => [(0,36899583293,233266747428), (1,196367164135,233266747428)]
 | 7 => [(0,36899583293,233266747428), (1,196367164135,233266747428)]
 | 8 => [(0,55086641,96470946), (1,41384305,96470946)]
 | 9 => [(0,55086641,96470946), (1,41384305,96470946)]
 | 10 => [(0,18107,21762), (1,3655,21762)]
 | 11 => [(0,18107,21762), (1,3655,21762)]
 | 12 => [(0,1,1)]
 | _ => [(0, 1, 1)]
def scalar0_12_32 : ℕ → ℕ
 | 9 => 0x9d9ece0a23b892fdb476aa3115e203bb7128
 | 10 => 0x1015a2201ecc7e26693925b481938450114d0
 | 11 => 0x1980db260ec5d3b5e63efb62d76e451828c20
 | 12 => 0x277d215e05365939b63e64c718a86d3f3f0ae
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_12_32 : PairBank := eval%
 buildGuardBank 12 9 stateBankCell gBankQ12 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_12_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_12_32 : PairBank := eval%
 buildStepBankFast 12 32 9 15 rad12_32 quota12_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_12_32
def bankAt12_32 : ℕ → PairBank
 | 0 => bank0_12_32 | 1 => bank1_12_32 | 2 => bank2_12_32 | 3 => bank3_12_32
 | 4 => bank4_12_32 | 5 => bank5_12_32 | 6 => bank6_12_32 | 7 => bank7_12_32
 | 8 => bank8_12_32 | 9 => bank9_12_32 | 10 => bank10_12_32 | _ => bank11_12_32
noncomputable section
def V12_32 : ChainDetailed.Page := pageOf 12 9 bankAt12_32
def Oe12_32 : ExactOffers := exactOffersOf 12 32 rad12_32 quota12_32 sharedEBank
def O12_32 : Offers := offersOf 12 32 rad12_32 quota12_32 sharedEBank
def G12_32 : Mix.State → ℕ → ℚ := guardOf 12 gBankQ12
end
end Uniform2754.ChainDetailed.Product.Cell12_32
