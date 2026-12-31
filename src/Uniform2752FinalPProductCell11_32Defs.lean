import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductEBankDefs
import Uniform2752FinalPProductGBankQ11Defs
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell11_32
set_option Elab.async false
open Uniform2754.ChainCompact
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ11
open Short2755.Primary.RootGame.Alias29
abbrev stateBankCell : NatBank := stateByRank9
def rawRad11_32 (j k m : ℕ) : ℕ :=
 match j with
 | 0 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x731d7a38f0f3c9e4558e6112f92a3a4b
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x29609df96ed6834ff026a1b3bdb542a226
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1269171f715a038fa198fdf2cdb6d8dd5e3
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x3db4727248255f02a612068b4978fa8d1b2
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x984aa27557ab3d40da096668ec55344d24d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x1401a0a8354dcf8f5768709861569c4c494d
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x2619afdbe75ea45f13a8639e6047e86fc3e2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x43d9e5e06ad5941d7e2743381c12b3dfc1be
         | _ => 0
     | _ => 0
 | 1 =>
     match k with
     | 1 =>
         match m with
         | 0 => 0x19acad1a0f84c52c5e3f4ad5eb6ef917349
         | 1 => 0x1819d108d40fa62c64a00432868ee5ba3b
         | 2 => 0x667243375401fc7b14c3708febc61ced
         | 3 => 0xd2b4f438d7fc15ea3f9336dd9766eb
         | 4 => 0x1307b5693381dd1e3c0fa2da2a52d
         | 5 => 0x14aa00bb0779d421f1940b280fd
         | 6 => 0x1261ef6e27129fc3e538e7fd2
         | 7 => 0xe49c4a4a43fda9944b11cc
         | 8 => 0xa1ccd012e41e0ed7d558
         | 9 => 0x6b0f1a562d0d4d4b26
         | 10 => 0x4362079fc6bb9459
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xacf1538fd9e19b4ba02ca904220d0c0749f8
         | 1 => 0x22cd235ced465b61729e7f8eb5213928b86
         | 2 => 0x3f1413680c78b2bb20ca5256dce45a758
         | 3 => 0x5583ad93dcd4c749d6e9083aca67cbd
         | 4 => 0x5fa27e3a5cb61c1e5efb3a6a9084f
         | 5 => 0x59c6ea4c06324222cdd96488c0d
         | 6 => 0x494e758b3725cb360f70d028d
         | 7 => 0x35fe1c104aef84ac428a238
         | 8 => 0x24de4101e68ed679e71e8
         | 9 => 0x17cae4e96a8232382fe
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x43d3497ef389f4923a096e99bd22a90316528
         | 1 => 0x8ac9a3215ca1eb3324ac64dc8cad5d122da
         | 2 => 0xc360b2ffd5c3c3fd363418bfc19684dcf
         | 3 => 0xde30efe86555e9b6b987727f0237bc3
         | 4 => 0xd939a0b9bd9dd1f6a29e22b0c4b8a
         | 5 => 0xba2cf1e5b09db452db5b8146968
         | 6 => 0x8f3c61f66c391486c57139c86
         | 7 => 0x65636993b77890c1984e5de
         | 8 => 0x435b2527209b81bed258e
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xd8af717a908f589be6241f1fed41e1450df13
         | 1 => 0x15c86aec6d6011690c02c1901b52948a0477
         | 2 => 0x1a8ce5ab8752e3ed010db1c9e127206e72
         | 3 => 0x1b3170d2068ad5016f07b2757a9e6a6a
         | 4 => 0x187a699c95c274bb5adbc2358f1470
         | 5 => 0x13c11894be5daa458ce0e545fcb2
         | 6 => 0xe9253ec8f559d545a8febc658
         | 7 => 0xa037bcb1bd7d176d939aba3
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x20a341b2689ba6a56165fd469f188b64061071
         | 1 => 0x2cdf4d766959be91b003d3abd09af2f351c7
         | 2 => 0x317323c6b49df8c629260670f9720e1040
         | 3 => 0x2efca4bcbf0281aa9bd75cc2633beced
         | 4 => 0x27dabfa0bc4463ebc234753aa1b9b1
         | 5 => 0x1ec0cb12b96a64162109eecd5e0c
         | 6 => 0x15f4a15bfb5426b3c09f4a3ead
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x43a6b2e4444bb5f4f285051ee718ded2f1d621
         | 1 => 0x52ef75969c85d0112cca623e0f24a3172973
         | 2 => 0x54928d60de58580f4dda4aeccf27718357
         | 3 => 0x4bc6f8cfeed1a7ca6ef9b88e64798784
         | 4 => 0x3d5aa19217751308c30e6841fbcc50
         | 5 => 0x2daec5c6b98c75b43df362264562
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x7fae0b880f0d8fb4ea5ea9fd7fb25007071774
         | 1 => 0x8f1ee9e3a3379ab67911d7dc5950b93ce5a1
         | 2 => 0x890af0e4edbac9fc80572fd73407d352b9
         | 3 => 0x750224c9ef84c951da1768ab23be29c3
         | 4 => 0x5b30d9555eedb1275aef80e1275be2
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xe1f9ca3886967f455d1a7d109c8190f675af17
         | 1 => 0xeb7ffcb85c46fa6ca79f1cc36e43d9d2db64
         | 2 => 0xd5eb872cfb47811bdafc5c8213117b7d11
         | 3 => 0xaf5881fe741f52d9ef5d669333ec6ce0
         | _ => 0
     | _ => 0
 | 2 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1aff4be57f824586ad287c86c4918ca25
         | 3 => 0x370c43dbd9842f20bbe098a9322b9dc0
         | 4 => 0x21a9ddd52150b31d1326439da1dfe28
         | 5 => 0xac75c486d1aaea2070e86b9222eb2
         | 6 => 0x23ee828d27ed41a518bff75f3706
         | 7 => 0x57b9ded0f2a692232e3ae4cc4b
         | 8 => 0xace0b24fc00a7c07c5c3de58
         | 9 => 0x1255b32e4da7fac35519262
         | 10 => 0x1bf03a4d3c65a9dd29e8a
         | 11 => 0x274f26af6371d1da46c
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x25e7c11caaf4f4eb53359f813cdb825457110
         | 1 => 0x9d3b641866b6f1d8aec6574111c5a18a70db
         | 2 => 0x4e70ffda50a4d93efb5a9c8c6481f320652
         | 3 => 0x133329b582c707e1b171e98cc0e69c8e43
         | 4 => 0x355959ba9fbcc2773ac83ddb53392e46
         | 5 => 0x76843be5220e25b327d429ccf63524
         | 6 => 0xdeba0b453721de0e1c1792f742a6
         | 7 => 0x170d5354973a25c4cb98979cfaa
         | 8 => 0x22ae4e8b065845b9aec8c99b1
         | 9 => 0x3079e127dfb53f8d3e3f185
         | 10 => 0x3ffe4b511b6efd421071f
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x1fd0308f253433d260cb9ff46e8cd6546836c03
         | 1 => 0xa9ec1e48b4ba604eb80f63d27bcefa685bc1a
         | 2 => 0x22a532dd1111d7431304f4891260a5e90b85
         | 3 => 0x54d7b586260642719a14553488374d010a
         | 4 => 0xac7c5a8d9af365acbdaabcea6745c8ec
         | 5 => 0x13237a985d092f6b212929f2e1d10eb
         | 6 => 0x1e9a3d88f24d29ab7594ee0db6fe2
         | 7 => 0x2d119d05540bc7e4d04f0f51a63
         | 8 => 0x3e2edd11de380d1f352483841
         | 9 => 0x517113c59a62a63e6e8792e
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xd457f4e3c2b57a9587068a952e8e4f62b7e238a
         | 1 => 0x2a6908ec62ead4cc840154ec432ab871394eb8
         | 2 => 0x660fffe9d83db352df7870bfdde49a2fd413
         | 3 => 0xcceaa3883fb951bcb69aedb2383bb3c687
         | 4 => 0x1699499e438539dfb3a808d2a7c604588
         | 5 => 0x241c2cf2079183b4569e642941bdc8d
         | 6 => 0x3553fb614a02eb1f5b326888aad6a
         | 7 => 0x49eba75d2a8a29c8dd7077d8ca6
         | 8 => 0x61573560479e948a54039987b
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2b4ecf4ffd736b80fd6df553c37c6aa8f2c2705d
         | 1 => 0x6c379298143cc8f51dfb00dbc72d3691e2538b
         | 2 => 0xde051990a3156c245d9ad8dd061f4fc5b54a
         | 3 => 0x18e00873147bfe93d52c00dffd170f6c4e1
         | 4 => 0x2850e3a8c92c2a1343743217192318e0f
         | 5 => 0x3c58d0c30eeb6c0aeef83cd36aa0aa1
         | 6 => 0x54b6aada4cb85af1ff7583ca31c36
         | 7 => 0x70dacad34cfb398b6babb7f426c
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x697bdbaa9556f7929583ee6c1bbcef17e7643ca9
         | 1 => 0xe2b0202adfd68dd88172e84254e4d0b0ada4a7
         | 2 => 0x1a315b736f27b3c33aade9152d0bc3853d5a4
         | 3 => 0x2b76e27cfe77929038b989663bc7a135e45
         | 4 => 0x425edfb1accdb5d5c80f4ccb0bce0954c
         | 5 => 0x5ed017980da48b992d7f611392d604b
         | 6 => 0x80450a5970d765ee06374873f737d
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xdc0e7a3e14c65bd2de4bc920b2a29ef52960df68
         | 1 => 0x1a997444ec6769ae633bc10f846b5209d2a2e41
         | 2 => 0x2d93ec9cad6b4950b0ff62cdfedaa8b1f4c58
         | 3 => 0x4760e3d91d828b252ff0b10b37d33cf3333
         | 4 => 0x68278c12b6f67acae7fe258136ab9ffb5
         | 5 => 0x8f824d3a9b9922a98d1e5813583e296
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x1a12169ac5a55aa70625954f5ed5d03be8984bbb4
         | 1 => 0x2e90eaf8af8616dd3c257ea8ef01f36cdccaf6f
         | 2 => 0x4b369ff843e7f5b5197c5cc899284fe6911a2
         | 3 => 0x70826eb896e93e10261a8a0dba4f4e52d1a
         | 4 => 0x9e4b6fe2f0c4e4600261c83f6af736950
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2e49a3c92174ee137380bc02a88a6ac224aef5638
         | 1 => 0x4da2667528d46d11fa25041c3c532df1e0566f4
         | 2 => 0x778a1bf8d9ac5f36b09edc221fe22d70311e0
         | 3 => 0xac34a8577b41c2a5e9ea955db6d0dfe0c9a
         | _ => 0
     | _ => 0
 | 3 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x5a2cedd9264352ffc24e43850e18f7a9b06
         | 3 => 0xb7b51e5e47148913bff4857187e8c69c67
         | 4 => 0x7052b0c7517636fa8a2fd13fb37502586
         | 5 => 0x23f7467e2b37c28eff185776f6da3dd9
         | 6 => 0x77e7be74ac570296565bad5bd5c127
         | 7 => 0x124c779b2102faab89e7b40ed6e46
         | 8 => 0x24108c6de5c989380bc4461b3d9
         | 9 => 0x3d34672e22bd247d930049698
         | 10 => 0x5d45b6467332d25e526a21f
         | 11 => 0x833eba17ba476022c08b0
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x7e9d94c93bf3351f676d1faf37173f12ddf90bb
         | 1 => 0x20cd60e208e5ac0bbe3f1aac69c3f623fa7868a
         | 2 => 0x105bb90ff7e24e425dbe3054f72e7051eaae5b
         | 3 => 0x40106258d1ede3a7d01f08e07766eb9dc3a2
         | 4 => 0xb205eed6591aa2fa08bd022a4e6e76560b
         | 5 => 0x18b857a824bb6d6bd0e4bd177b2d46424
         | 6 => 0x2e75fa68225da70ff99bb0b8d6cd9cc
         | 7 => 0x4cf23d78dd630e722e34a9030cbaa
         | 8 => 0x73c5f939d3afc18a78e19b70192
         | 9 => 0xa1d6cb533ae55399cabdf91e7
         | 10 => 0xd5a922961f6cecdfaa9bbab
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x6a2f75cc56da37598453a6263ad73bf227b2bc18c
         | 1 => 0x236fb24b08ec727e665404545450a0f06a3b5e04
         | 2 => 0x7399b3e0923d856cfd8340e68a9386ee11ea8f
         | 3 => 0x11b1d49ef17ffa4290762f312a1488daa0ac6
         | 4 => 0x23fa0ab16801e632eb1be93277162f13c48
         | 5 => 0x3fe05541ebfbacd8ef3a69387184fe1a3
         | 6 => 0x6625bd975b6bcc7f375ea4b07f8928a
         | 7 => 0x9672964f4c97e8a6327e2612ec103
         | 8 => 0xcf986a53993a6fa5fa7569aaea3
         | 9 => 0x10fe91bf259107015489b025c0
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x2c49184702e456317ffa66e525d906bc60f52e3892
         | 1 => 0x8d826585363985e9f259489fb3f40efb67505dca
         | 2 => 0x154919dd1d2625b129711c6ce601f5f73da2c01
         | 3 => 0x2abd6dc330e2d91d9e89b1ad3dae815a7352d
         | 4 => 0x4b6c3a88bee9af2bba71ff2530ce719d7ea
         | 5 => 0x7886ff90af353d8301966fd0742135900
         | 6 => 0xb2034a789f7feca1ab153c9195bc14b
         | 7 => 0xf6c5c53d1548babd75358cce1dc54
         | 8 => 0x144fb81fbb18a371978fcc021229
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x9081dbe214a7e7469f637237a99f4a8c759d84e2fc
         | 1 => 0x1691934042cb247ba6a05be2b3e34f73513bc4322
         | 2 => 0x2e4e44dc1b9ba8434aba3340e9c1bea6bcc386a
         | 3 => 0x53045fa3f48309931130bfdd36dd78210811d
         | 4 => 0x868f95f832beb32ac3c15d3000285eeef3f
         | 5 => 0xc96f624f53c91f8224cf50e3ade01a508
         | 6 => 0x11acb173dfb36a55059b9ab5186761f9
         | 7 => 0x178c3b9255f241a01ee5363ec7a65c
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x15ffa0bc7fb3c49e1a0768007e27c3b2c8ed89ec836
         | 1 => 0x2f47242483690069ddb29840d1e69fe706245553e
         | 2 => 0x57694ba0cd48ac522111aa6d39c22086f0e62fc
         | 3 => 0x911044ff918826b00dff9c640882efec28dca
         | 4 => 0xdd887ea02b06f624930242ffc4239de5711
         | 5 => 0x13c7ebfdb6d04c86e04d4a8478f051401f
         | 6 => 0x1ac36340572a917df40ca0e095f73513
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x2de4dc886729f3cc2d215bfb6238351e6fe677f124d
         | 1 => 0x58c3dfc4465e5425059aca1a3433c09c4f851a47b
         | 2 => 0x981c6ed6a6390000d925dce433e08b2a96ecb92
         | 3 => 0xee3d29adf2453ca5fcea9f2be096128f0f493
         | 4 => 0x15baa241e36f18502536c572ae2eee92fad0
         | 5 => 0x1df1158d4551888ea18b338e7793ef1213
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x56ff8837eff40f0444e0de670b68fb9ecda89eb16d2
         | 1 => 0x9b673a6ebd9927bc4a5e4a87592a82a5b5aeebbd7
         | 2 => 0xfb073bc2e875582d2d51794bed7d5017ce3f0ab
         | 3 => 0x17789c09acb1324127005332fc867bfa12f4b0
         | 4 => 0x21067b02c4b82fbb93d31777e9bc9fa143dd
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x9a780f55448ec6ea5d40ff335d1a3983562c528a6b8
         | 1 => 0x1031918ce3b68dbf489c0759d56a2cd8a00fdfbfe4
         | 2 => 0x18efc8c289140b06a86f230ca10f02f99806d3dd
         | 3 => 0x23ed178223c8c4246e89c84a031b787f0d481c
         | _ => 0
     | _ => 0
 | 4 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x12d7e7d5b72fd70a05f4935bd5c895ba9e7d57
         | 3 => 0x2662c9e74ff7c15453ac01425c44896a02aab
         | 4 => 0x177841f44d4355da436ced3c177494fa9bda
         | 5 => 0x783dab83d4b0e8d79506bfdbd3269354d4
         | 6 => 0x190de613631da196db9116c22d7159634
         | 7 => 0x3d2d4d76eb85398dc57594e7ad43137
         | 8 => 0x7892e6b3d6f829581ba9312aeee1e
         | 9 => 0xcca01dc929abccb4b7a9e753e34
         | 10 => 0x137d6d758ec5b75b97de539072
         | 11 => 0x1b6cc074bf68b4e198c79c06
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x1a7545654f32f6091b574e71f0f1da5934542907d8
         | 1 => 0x6daaafef6251f120c1a732eb5700417a3db96f4f8
         | 2 => 0x36b051c6a8eb18162cb064c0fd977f7fcce56cae
         | 3 => 0xd62d88e7198cc42ac44565ffc6ffd0665e4aab
         | 4 => 0x2532b09a34e039807eb5ae02e9ab8838ff867
         | 5 => 0x52a5196c34f00f56fc4dc0064417570e4c9
         | 6 => 0x9b5497515e401c42144b9ce5366d02458
         | 7 => 0x10140b40a99ec88f132d70413f5c0bda
         | 8 => 0x18310aef4e7417760ca94bed1928f3
         | 9 => 0x21d14859a4217e31b682195f7f30
         | 10 => 0x2ca5740887d33890a8aa8eeb21
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x163013ba0f91ad7b10b192ddd1b662493a56a9740812
         | 1 => 0x76785b84ec1fb1da4b3cf50ff24b0221cfdb064de0
         | 2 => 0x182793b61939afe786ae3e9dfc7dfc1f7b6caea10
         | 3 => 0x3b28268179fc59cdbef20843fe5abae890db0b5
         | 4 => 0x7847445004e84e516be491dafc51b8e623d2c
         | 5 => 0xd58df543902c836f4390b65d798a33a31fa
         | 6 => 0x15581c1ca349964e642d64037cfd0c37ae
         | 7 => 0x1f6fdae3b88d78b0895f8cd6bb686784
         | 8 => 0x2b60ea1f148b8d965fc5146a3c79f4
         | 9 => 0x38d16aa2ddfe91aa34c2ec6710be
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x940e24a2ffede71a7dc3a016f14baaf0ed24154b5bba
         | 1 => 0x1d917851c642f60a5191ad60c29563fd296bc4aa9d1
         | 2 => 0x47296e3a026d7a60f323a2e90a02961bd023d6923
         | 3 => 0x8ee39def95f3d663311b3a62fba8f222a9c4a3e
         | 4 => 0xfc281fd6b652d903bc4aa3b0e30c8984f46fb
         | 5 => 0x192f47e7677fabf4a41172455ed89b437d53
         | 6 => 0x25325fab7d0b1f5b7d7b303580f2e0008c
         | 7 => 0x33909738488cd2ea3056972a3f129098
         | 8 => 0x43e85eafe5b686cd91231eef6c0ee5
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x1e31d70c7c84b84e507e3d71e32d3d52eefa0a9cdf966
         | 1 => 0x4b738df1da16173cb4a550072ae6eeb3ab3777fc8d9
         | 2 => 0x9acf590eff96540dcd57931d74e7dca67abc92b11
         | 3 => 0x1158bb0c70b3939205cc85d1c56be5f970095c17
         | 4 => 0x1c1df2a9962f82e23b11ebd15df30d943dc299
         | 5 => 0x2a174305b81edf21bc98961783dbbcbd3aa1
         | 6 => 0x3b1768990cd3e217b9476616122b3416a8
         | 7 => 0x4eba4f87491788a0647f5c721224fb01
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x498b9d7d24d6a91bc42f32a2caf27084bec0efd524672
         | 1 => 0x9e0f49a8f5af56ff70e5914c5554824f816f6b8a31e
         | 2 => 0x1243c5c0a2885d51c74ea5374c81bbba94c62532fe
         | 3 => 0x1e4fbc58938e58635308694d396773438e7ac4b8
         | 4 => 0x2e4a5306889acb57376ac1b7e9b15c01c4814c
         | 5 => 0x42222a139a48e3af9cdb584961a5b050f9a7
         | 6 => 0x597a518e2caf0ffb68420a107d3aaa8afe
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x996ecc8fa71498208c779c802497066eede7abaa9590d
         | 1 => 0x128c2d8daee6ac192e26321e9838be32b61acfee35c6
         | 2 => 0x1fc8b268d9c90d2e92c9dfad502f904baa5ac9ceeb
         | 3 => 0x31c7ea2ebadd7144c380f8d6aac4f88919f181b2
         | 4 => 0x48a572f9f0a10b360ddd0f507088c963b95793
         | 5 => 0x641aaf9c15c17c1237154469091bf1e770f1
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x122da69d06818ab9f42827ba6a423e8aea1b6028df8b82
         | 1 => 0x2078c6f09138dab94af7e03bbda6ea1cb2225d3ee088
         | 2 => 0x347400d6003b9dfbd0ac8b99297f4695a6731904cc
         | 3 => 0x4e7869296f23e98379da0930dce28a9691b497bd
         | 4 => 0x6e69cb0088d64dce7aefba8445fd8162b9d5ce
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x2046c839606733a7323aafc0cf950e9e6d83d38a7ec474
         | 1 => 0x3623a174bd3bb5e1899c2904a60ca6ece5bfaae08bee
         | 2 => 0x535ea806025b2def62c299fbbc0f24b2278388c7d6
         | 3 => 0x781c779075b7c5a86834f17822a02e72d1dc0076
         | _ => 0
     | _ => 0
 | 5 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x3f013a868ec04eb3a2b3706340dd3b2df219dc8e
         | 3 => 0x80590576561b0996290a4345d8e89d26cc16160
         | 4 => 0x4e796ee66dc755ffc7cec73bd3ba1294b7cd2f
         | 5 => 0x1920b545864ffc75dc446f16552264ca490b8
         | 6 => 0x53c5f50041c8ef2d2410991f4f050219381
         | 7 => 0xcc8e45a24fa990edf5da14938c2eb6d62
         | 8 => 0x193289488c6c6e0db39beb0c46117114
         | 9 => 0x2ac320a5e5805c010535e778c0a655
         | 10 => 0x412ac424003e583c7c4dd3f6a9dc
         | 11 => 0x5bb2892d8ea4790772e80e2315
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x587719b88eab0b24616b265a095440f38bc4e8a42c5c
         | 1 => 0x16eaeea35d1eaee1798e72d219b77c7a213234bb0c42
         | 2 => 0xb6dbe83faca14303cdc1fe053e3e235b7fee71a705
         | 3 => 0x2cc22ee1d1d0e0fe411517c1d56eae5b0b95be2ec
         | 4 => 0x7c60b20d38420f20275a297a47e58cfd56fcd3e
         | 5 => 0x11456624536dcc2e30b435628c5c0858f955ea
         | 6 => 0x2075f9d0447350c29dad669ea0a1584a5b4e
         | 7 => 0x35c2a4f3639e22adf5a1ccd746700bd17e
         | 8 => 0x50e34fbe1cbca5fbdb3eef753eaf2786
         | 9 => 0x7112a4ebd53050258a5fe3956ac3c5
         | 10 => 0x954766bcf78dc984bae97df8441c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x4a2ffd782615c19e6aba5ba5f7f74f785af20e5c9d0fc1
         | 1 => 0x18c1edd702f4c54a41b8ae3ba6538b7eaf89a7f2efd66
         | 2 => 0x50c3ba95c4670bd6385f6953f597650bb26670d5e7a
         | 3 => 0xc5ccf96b91e03a60de63409338a9c679587cd32d0
         | 4 => 0x1922bdc8b8627152137b9fbb3c6a1f28ba903c97
         | 5 => 0x2ca0e3914cc634d798a0820197a19cd7f68f82
         | 6 => 0x475e1f9280a3dbd2b582b2c4e8e1fa481397
         | 7 => 0x691d2a5b0fa3d61fd512eec6f5a899682e
         | 8 => 0x910aa7834186f791e243cecf131798a5
         | 9 => 0xbdfa063de8277ba13587f630b31ac7
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x1ef0aaf924c4fe7d507f54bb5231d17794e8eb7eb7f3f99
         | 1 => 0x62dda37509f7484ad4e9a91f9eae7256ad6cc17cfbe9c
         | 2 => 0xedf0ef3aca67f4bee0c68c193028d4241297efcc061
         | 3 => 0x1ddc62735921a4ee670c9ff6e891f3ef0e59864d70
         | 4 => 0x34b20f7524a1908d2c1b23a0b91325c8abdfa5a8
         | 5 => 0x5435883344f29f9d6b8e4c05557506e4024ae2
         | 6 => 0x7c5f7b88f9a75cb2cffa9b0f39ac4a30ed3f
         | 7 => 0xac69e8ef4edb8d87b635cb4adc57d31d72
         | 8 => 0xe30e85755f8b6df3977da496bce9d51a
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x64f5d0e1f579c5ab807595ed53d72efee2c541e94fa5c1a
         | 1 => 0xfc4897f25618507397bcfd18cb12987a456f14bfe41ba
         | 2 => 0x205a207fee38330cd572da61a8c3abe46223724df74c
         | 3 => 0x3a005617376a1304646f3f98607378d8f821578e3c
         | 4 => 0x5e03879245ba4c7b27c528791e4b8c5786f0a966
         | 5 => 0x8cbcc26c317b9a6a29ad97188ef86627aa4ec8
         | 6 => 0xc5949932fd94c4e471ab4d3fc4bbb4158fef
         | 7 => 0x1073c53c83fa9d8c5f51ceaef7795eaf2bc
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xf5e8fc62533c9d843b60589915e35dfe6a3509dedcc102c
         | 1 => 0x2107f9a5dcd5c7bb1b51e63abe06cd0528b72fa32566e7
         | 2 => 0x3d123bc8bd7be3c868e27fe41c6a1c3470cb22b48b6a
         | 3 => 0x6559f989f38615d3b0764cb8c70cc7fa771a596e7a
         | 4 => 0x9ac773e6db27e891903e80bba54ac498b5b67e11
         | 5 => 0xdd207c8d7c4282b9e210dfb38b6ed2018e3a41
         | 6 => 0x12b2e374eca207d0fa95bcb63d42974e26261
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x20106e3253b5d1b51e74e0bda267abec9e3a39a2ab4ff839
         | 1 => 0x3e04526e5c5e4d37f1cfa939e7460c2f5f20a245c33456
         | 2 => 0x6a4669856c975ffb5c70e1e9ac3b05c4df88c151a1cb
         | 3 => 0xa6735c276c3e5c7d3460be102326e549bf48575b7b
         | 4 => 0xf2e769f32c291fd79dd48ed8cdc5673672c99a61
         | 5 => 0x14eb65708388c10ca6b9ca837fc7bb9611c789e
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x3cc83d305525960242a87d8b7e5461f3c6b80e1dc8f3057f
         | 1 => 0x6c9328aff54720556ceb58f88a4c749356ff0ecc4e9cd7
         | 2 => 0xaf62c0138a56b02bec3100932767beddccdc1bcaa185
         | 3 => 0x10660c5dc913d36bc7e7b46b80283bb41dd4e453b94
         | 4 => 0x1712ec60f0ac970f34e17688cbf3c999890f50ba9
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x6bebf9cfcd57cc15f73e9d4ee682b3eb85498132c027fa28
         | 1 => 0xb505fa4c52e3c770a536c069235cf9faf56758346c8bc1
         | 2 => 0x116c29e45644f36757fea836cf3440f3a9cde600dd7ff
         | 3 => 0x1919c26af3a4dd680d0dd62febe3d568e8d4be900aa
         | _ => 0
     | _ => 0
 | 6 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0xd29ddd1dd8e1e0574802ac4b6f87660d17d5d2aea3
         | 3 => 0x1ad2c0e775c6c0b5fab62d8b76e6f4651aa5284859
         | 4 => 0x10666bcb61b624a8abbddec857c4c70905877bc83
         | 5 => 0x54027daf870300171f77c3eac15bfcf16beb2bb
         | 6 => 0x118037d2579cd5475e2dad0b02a86a8f55b61a
         | 7 => 0x2ab82a132c1fade62143f1c35cc90b978509
         | 8 => 0x5429cb51ce07268bf6f5d3775cd91761f4
         | 9 => 0x8ec5c91d1d40fc5771cc6a66b39e173c
         | 10 => 0xd97b496fc48b8d281071af12927b4f
         | 11 => 0x131e265e4fd2942bff3d42afcd418
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x127bb8e63b6783037966fdeb5e19235d042cc75459a7552
         | 1 => 0x4ca09053772429e6e9dcbab6061f2663e5eae4c88d1b05
         | 2 => 0x26374139b076ed5ae926ffc0144ae682ec67316029aed
         | 3 => 0x95a5adaf2d0b47b041b91676c7b9a006ea5253d164c
         | 4 => 0x19fc3611241d2394e49469ad67ed444dbc267eb0ce
         | 5 => 0x39b7c5698b3fc7b9771cccb7859be391e9486dc3
         | 6 => 0x6c724fbc5e2294cfa3ccd1ad57cd2133b25935
         | 7 => 0xb38ab80073f847cc070b4fb08ecd37f6bba5
         | 8 => 0x10e096d7f05d33d644987cf95e07e1aebd7
         | 9 => 0x17955313cd6dc264b309699a554154911
         | 10 => 0x1f1f36a66aaddf80bd51af5481d1dbf
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xf80e7a263dd65d9049e5b934feeba677fbf971c61c938133
         | 1 => 0x52c8f0ee4db3528cfd5d5ae3cd893e3cd1b5c9360fabd8c
         | 2 => 0x10e0839ecbc10c134cbe960cc6f78923f0ede9faae44ad
         | 3 => 0x29534488069e518219c935595c54076cc4b1fd0420ab
         | 4 => 0x54007c29003034c76147f8ab0c9bfc8ae537327c3c
         | 5 => 0x951a0b08449453c206fcf451cc930d3ea54c2537
         | 6 => 0xee5bb8b18db9c8eed0915734a10dd88aed2799
         | 7 => 0x15ef119fc8f50e839da6bd1d6bd5d305a9df5
         | 8 => 0x1e410d8c22af9723185702ca02028876a75
         | 9 => 0x279c91a85f653b9e0fd9072ea0528bb95
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x6775228978863b702a3e63bee913832b0fe80f499a3e67743
         | 1 => 0x14a8fd59048e2dc72b62301ae08640fcab5675743b21b8ee
         | 2 => 0x31b6d2e2619682d12d4ae4bd6ec119dc24c276c4c9f6e5
         | 3 => 0x63ccd6688be8704738ad38614c273c226cab35bcf4d9
         | 4 => 0xb011a73fcf726801d107e5068d3584357924d86fa2
         | 5 => 0x11946de27e4bd8dfe98cad58959e76c01a8ee4e46
         | 6 => 0x19f4b1c75b9b343f155fb04b66524d2a01e01f1
         | 7 => 0x23f7ff6d6d4a88e83e31091defbab8f9fe41e
         | 8 => 0x2f59bb8c51ae28415e512059a1fd5587351
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x151928467c8d887610efae3edace8b225d005972d8e4e210d1
         | 1 => 0x34b6c3e4a43d70708228dfd3901a9cee631207865c15e896
         | 2 => 0x6c22a1bc14315b0ca092130c4d3cea04667fc5ff7a65a9
         | 3 => 0xc1d12bc7534fe0b96530db4abbf9470d4f93574c4d1e
         | 4 => 0x13a109ae0a2b0b22cb935f9519721b6dfa22ba54893
         | 5 => 0x1d6002bbdc2fac5c0a0f5059b260ff52d01a856b1
         | 6 => 0x2939b01a9df3e78400465f9cbabd9cb97acf306
         | 7 => 0x36e78cd1f05dc82627e62cf31a74207c8d2d0
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x33627d21c0f38e6a5619a09ddce6b691010d71bb03a5355b71
         | 1 => 0x6e6a0ad3be94f21d2148a355516bd4fcd94ffdb7dcd81de2
         | 2 => 0xcc18e07a64652c854a5cbf342a625cd4dd851e3cef6d68
         | 3 => 0x1529e9ee3536f18401237f730b6fadc0e6298396f3d9a
         | 4 => 0x204f791eb04715d6512bec7a24c718774ae68c1de9f
         | 5 => 0x2e2542327ceac37fbbea75ee0060c310b3b1357de
         | 6 => 0x3e698c7b4c937bb123438ea3d4d069b099fd67b
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x6b3079c0dfbfd36f5ada7f2b0a0e66ac4bc0068a3ef35c7605
         | 1 => 0xcf4734b4f203056bf081865b99396c1bcb9618f9969b6d99
         | 2 => 0x1631cd75fd3820ea7a7a08e025a1280f375ca0fc55849c8
         | 3 => 0x22c071016794cddd24578726e66b90b9ccdf12e447742
         | 4 => 0x32b2a7c6c0b75acd58f1e0a5e4399c85b03901de5d3
         | 5 => 0x45d618b1739ddd7a5b79705e7e1eaf7203323ddf0
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0xcb2b3dbe1b433a67c07cce70d522558c506dc684ccbace9cf4
         | 1 => 0x16ad6988a76bc3d4e566953fc03172dfa92e8a1a4b4f977e5
         | 2 => 0x249f40be990a69a82021ff82b306a3b851b994169dcbbb2
         | 3 => 0x36c545fb6ddd96edfb75480e127c7ca8b5bd037a6da65
         | 4 => 0x4d0a804977c3b2b3d4e8a78da5558ecb1c1fe8bc55f
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x168b118ca1d8da4e27e30e9d7d96e7131620dea4b0af79a6dba
         | 1 => 0x25cdcf62914556e79f53b0db29a93a4e38d5edc99e0377d69
         | 2 => 0x3a32d90876f0844870cac839efe6fc9b4f95c143f1e54d9
         | 3 => 0x53d236befb8be86abb5e7c8439d8a725a247b4adbf3ba
         | _ => 0
     | _ => 0
 | 7 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x2bfac555fe4ef03c2295e7a2382b48ffc6d30c625e6f3
         | 3 => 0x59d3d7110037d408bd66aaf88b8bcd1fa2790a8a7213
         | 4 => 0x36bf78f8e4ea24149c371e6b6b9823e42cb3e40ac5f
         | 5 => 0x11703c4ed9b8cb6a48571aa580397601f592116b44
         | 6 => 0x39cc7ad9db1052ba43219e0d7a9de96767fc24c3
         | 7 => 0x8c4acbe35680bd75b16278c7b6a982bd5c785c
         | 8 => 0x112ff9e048e828f3f1c3812fb6a1729e05d62
         | 9 => 0x1d074281f3ddf725b08fbe0a94bc639f7b0
         | 10 => 0x2c0cdf5dc2c252d0bf5b05cc21a2830a9
         | 11 => 0x3dc05f92df6fdca9d90b50de72ccb88
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x3da60d89ce69a65e11d10ac87eeb3445d7243ffad57c07f20
         | 1 => 0x100765091403efb21b333c97f771edc963207e1511e83ec02
         | 2 => 0x7fb9c19862b7b3f39ea5a2195b7721c5c7bd4f5e48e1fe5
         | 3 => 0x1f194dd911a35f9c63f5b92b08782dfc18b385e8322c0c
         | 4 => 0x55f441ab4e6520ff82a825e8301efd3af443799b0214
         | 5 => 0xbdfdb2915cb5a936d0119f01a17b33a5e278fd6045
         | 6 => 0x1635705803c6ae21be3c3da61ffeb9a04e4913b0e
         | 7 => 0x249d3122e396ba73277d14e8ef68aca7d7ae581
         | 8 => 0x36dc5d1544448e1e7ebc686495c0397ebd289
         | 9 => 0x4c6686279e89f1e3d3bc9336ae32ffc6f5f
         | 10 => 0x6484c9522757778431964aeaa578dd14c
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x33e5b65a7e4c0bbeae26495508af334a0ec02f149fa4d4b939d
         | 1 => 0x114a1cdfb45ec79d22650ae0005ba7dbeec2e2aca708e01996
         | 2 => 0x3820e76272cdc10138c04c5acb7f2827f3b1951e607258e3
         | 3 => 0x88baa3efd303dc9b7a5f10ad57b0396619407914530ec1
         | 4 => 0x11499e8568978edf556405e82072128ecd4c6b15c2627
         | 5 => 0x1e8d11671f8ea4da2bb3c27767e8999b014b4ea088e
         | 6 => 0x30a4ea843f9b8084ba5097c7acb36fdd88101850f
         | 7 => 0x475bdc7b832170a6efed237cbb1bfeb60d8ad54
         | 8 => 0x621a147373b6c8b13d8cdd22dd00135bb43ad
         | 9 => 0x800f5312a9ce01166ad7ffff9da5be7eda5
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x159da4efcbb5ac2e677d32ab018f6d251bdaf2ef095bd6e10be4
         | 1 => 0x44c965d4bfc36847d2efccd7d19aaf194f8cea91744ff3193a
         | 2 => 0xa4b385ee8f5093cb7079d64f4bd34f15fd3577005979d066
         | 3 => 0x1490d15241f4e86cd418a6422f1480fefd9330878e2c01e
         | 4 => 0x241f923bceeb3e3f18562253cdefc439957759740d558
         | 5 => 0x397a3d179760b40689131791926d0106d1568fc40cc
         | 6 => 0x548d7a7d3361ef5b62a7a79f728d01de217285935
         | 7 => 0x74c7761de9f7b8c01e1bbc2348da42803bd5a4c
         | 8 => 0x9943d44a7f3fae0fa4cb7cfc8ac9c17453bf1
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x465478cb66173e6b3fab2cd0c77fee9f80227876a015347f8272
         | 1 => 0xaeeedd9486c71d0d3ba0380f6657f3fb11c473f56e7c886c4b
         | 2 => 0x1652612bbf9c39b3bf5e954114d6133b67efb25428086353a
         | 3 => 0x27d4812703dc3e40ab7ed8d3d94b908417a37e4f3b25bfd
         | 4 => 0x40473fd3a5818f2e52beda87af8bec0aa2669ca3c58cb
         | 5 => 0x5fd5b26498d3b4e52ee9ea56004ced1b9a8355219ab
         | 6 => 0x8609a45f760d797f1b623df97f0823e87c708d6e3
         | 7 => 0xb1f51fba71f26e50b8216e79a4e922ba5b6ac5e
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0xaacc0aeacbffd89d0bbd09301d9459aa462d5eabb47f1fdeec56
         | 1 => 0x16d5cfe6ee468a0878fc6c1ca4b0dff2c494813531e44ef342b
         | 2 => 0x2a053ed53528d2ede7589e55ec70d27d3207c992ace2a5826
         | 3 => 0x456cc248643e8fb95890c386e79a35d472fe0121656808b
         | 4 => 0x6995ab3b27f6bb17c858951ea65f0a4650bed7119d449
         | 5 => 0x96447eca44907bf8e89b29eb72412aee03867af11c4
         | 6 => 0xca965a9edb06d07afe010856db438b28ba4f7bbd4
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x16354b0b7eccab72a48eef332a681ac5a943407e934c87e64ddb5
         | 1 => 0x2ac22172af36ab9b538aba6f4676306dcbcd2f5ed321c0d402e
         | 2 => 0x48f15721e04206a32c069e634270f136f8ceb17e55dfb716f
         | 3 => 0x71c2fd976f34ebab6e8c90c5389220703bc605a44894a4e
         | 4 => 0xa55cf2377e9a8a643f5a8064fffbe1a4f4ee479084869
         | 5 => 0xe308d8637d0618bec6dd27719356f9c6c9680193e10
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x29fd3fc4c75647e939f44d14b1dc2c00b2ed9b3d088eef22b199c
         | 1 => 0x4aac86024c70fbd4f11eb4df652d9316f644b85bdd84093d3fb
         | 2 => 0x781b1b0ec0e2d593e10e52e88b202539846bb0ac308e3374f
         | 3 => 0xb2f4ae95c156cf779bc475185f63ee86461a7153a16ce5b
         | 4 => 0xfadc58a12254abbc8e40858773584892cd69b9df72f9c
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x4a5f5d1c4fe3d19ae7d2ee931ff4a6ff231275fda1f772f779a7d
         | 1 => 0x7c37a6168bae479fdb89d37fe7e5dbdaba888a3226e852ba533
         | 2 => 0xbe7fb4a4f79e13985b68059e148e67a6960efd8f22a96679d
         | 3 => 0x11165b3dfa6ee25813eb45c9b7aaf2d051ef14914dd9b3f0
         | _ => 0
     | _ => 0
 | 8 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x8cfe6da63cef1623379dfa84154f446ecde660251bdb03e
         | 3 => 0x122604478078cceb923d7f951c8dc69b7d67dba0acfed96
         | 4 => 0xaeb15a945c094ccbb99704734e8d61a247d884316b4a0
         | 5 => 0x37120e237aa118b0b541a895a9ff6ecc53998361d40b
         | 6 => 0xb5108f06beaeb7bd2bb38e44e2a3444fbb52201820
         | 7 => 0x1b49e0283d7d8024ff1ca40531593ca1ba66e350b
         | 8 => 0x353215f73f90ef5d17a2dcf1e10dd0a9786d2b2
         | 9 => 0x596a1121269f773657388fff6658b40b79201
         | 10 => 0x871c89a9fcaec9c91cd7a81bd4a00628424
         | 11 => 0xbcaf3192b54acb246f789028dd509fab7
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0xe2689a856654d900fb9857d65f6c26da839612658fc4a00e907
         | 1 => 0x35effa9257af01458e0e7e7f6317abfd633c100670dd818ec7b
         | 2 => 0x19cf80bb10646a2745ecf6a7fe4cd7cd18de577f6af15c79b0
         | 3 => 0x62fcafa54af33f8908a96bb2d7ddb128945aced9d82efa48
         | 4 => 0x10edadf777c7c3f445ef702bac3ce8f13d49f0bc1fd132f
         | 5 => 0x25231252064dcd89d08f2556b1304a979c6330bdb26e5
         | 6 => 0x4508d22aa59114dcd03e101c395fa34f957675e0b50
         | 7 => 0x7139abb93d296b95c7eeaa748a009a1ba22e863d2
         | 8 => 0xa8e33631e59c0797265d34bd96d172bf02fa177
         | 9 => 0xea40a9b919ce2e72a854dcd673484f5426cc8
         | 10 => 0x13314dfbd18c24ac6663d70e1fb2abff0204
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0xaf377aa65ce89710cda259c75218ae68f9eea686c68e8883c5e2e
         | 1 => 0x382089aa528abb80c7c5c8c3c78f3cf27658c6847be3942fe5ee
         | 2 => 0xb3088e61a2575a0ce3c8ea05837bc0823b700d9754a64b9c08
         | 3 => 0x1af5c3cf8f94bfe1abe2c6eca42d7b43e258cc6ca5d9d3a6e
         | 4 => 0x361b72fcd0ef5683f93165e3a2d610cef805f70e176c682
         | 5 => 0x5f05aaf702b2008138654e71ecf52d785af041f9a1377
         | 6 => 0x968236e0a34b1467aedb6dfaeaa10ddd0c42864c39c
         | 7 => 0xdbcb2051549777ea27f9fa5bffa6c9004fed2bbf6
         | 8 => 0x12cf46353024ee9ea64f5a1b5d0a767ba96c6314
         | 9 => 0x1876fb935ef42a32799996a233c7b94f92d35d
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0x462b7fa7a2390b05d0453876eaa256f291435c7d6eee450a48bbed
         | 1 => 0xdb59f01596a248891732863e8e63e7dc39c2ae24dce99d3540f5
         | 2 => 0x2079b7a773a2a72f30343499677d580e33ea321588006f124e8
         | 3 => 0x40612c7ce3b36eb21b04ee0e53c38c091025b1b605414affc
         | 4 => 0x7063def9abdd88c6ccfa82d1968e48e2f5eafd58c8c0ee9
         | 5 => 0xb1ea91f18049e45a8c6a51d6b9380cc5077d70258c66e
         | 6 => 0x10490fc662579a3191ae5395d63be4d6e0d2a9cafad4
         | 7 => 0x16675eaa3efb9e95b3c7ff7cd7f8a6810510a3cb6a
         | 8 => 0x1d4c6817a38c7dd132e2339799bacb809300c7f9
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0xe09819a5c697f55d0eb205fa3284fc2e2ec89dfff83a5a74a2ddde
         | 1 => 0x22874a76853d240afc05ecbcadde691b2c834098a3616d0b290ea
         | 2 => 0x45f1c3072fba99450d2505b1b98ba6d19066e128a5f26300a0b
         | 3 => 0x7c0a04cc6eb779f2260c1122c8e96772e6289632174d832c1
         | 4 => 0xc726dc72c6a218db84e56a13152ac36e2054c415cf39bd0
         | 5 => 0x1279b8776a1d226487f53228caeff2c09feb0cee95d375
         | 6 => 0x19bd1714b480b3e0e126dd4be8f6ad5e3128d855aea8
         | 7 => 0x220ce3bc9865ac4d64137089e0595abc8a94a9ca80
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x21c77dbb9f1e0264ba57b46683cb078e7ebfef1a290773fdb3a912f
         | 1 => 0x47ab3f7258302bff232936dc630a8ce176e4b04eba903a8d53d06
         | 2 => 0x830ca316255394295dc5d30b249aa458770bb33785c09ab67e6
         | 3 => 0xd761edf738e402f147ef6145854aae60c58fd8943afa40a24
         | 4 => 0x14616aacbe0b6faf4d86e11f1f6a29a81ff7953a4e694bf4
         | 5 => 0x1ce3c509e2c9e107c547586d9b62b8d5548cd2096dd42c
         | 6 => 0x26ced39662c1777b194e19e68c11e780ec88e2313235
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0x45d92b19658ab31a729eeee9d84af5bc90af6a024ca56db8fc678ba
         | 1 => 0x8597a04b506e53c513801a65b8036caddfaaf90f0de0c372c1187
         | 2 => 0xe2aa232a20c850da9861149b4597cd4022b42b55362327d647f
         | 3 => 0x15fdde054ea47b9c238195e049e6692886835622493b25b9fa
         | 4 => 0x1fd616628355e4995a02cb1f38ff4e2886187dc9ae5f98cc
         | 5 => 0x2b8c764e6935968c5e771e9ad3ccf4920898e063c919d7
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x8376a97fcbee3b378a7034b38c2d08ac413ce296fd8465e32b9261c
         | 1 => 0xe8794e957ee49e626977d3b0dc3a9b7eb1657323f53ffae000f54
         | 2 => 0x1741d1d573fd520887b9754c18fa7eafc3fa312a40733b168466
         | 3 => 0x2281b0466e13e4c61b9fdb6c7e019a34390a21f8af232fb6fd
         | 4 => 0x303054570fc60b5f0fde189b25fc0c0920dc438c69ce67d7
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0xe800cda6ea9ba70a5ee1e3f3e7a515672ec6bd48b81808980cb9061
         | 1 => 0x1818e4fad1b907401537ad2c4f2bb0fa1d6b922afdef3bc0ea5db6
         | 2 => 0x24cb4238663e159337bfa62ed65a065a7184588546f494cecf04
         | 3 => 0x3499894918ba8546cadf44af50f74a4010d12b2e32ac3a9cec
         | _ => 0
     | _ => 0
 | 9 =>
     match k with
     | 0 =>
         match m with
         | 2 => 0x1cdeb8c813c7149a9eb1ae8faeb1bcfcdfe3f02f0cf5717a35
         | 3 => 0x38661ffcdf13d795f8b50c6b275387079211bd92820a14473
         | 4 => 0x21066e6ddd9b0d551324646bcabf2900c117528a86080a4d
         | 5 => 0xa309325fc268ea9fe022de340095c1d2e85301944490d7
         | 6 => 0x20d0421549a80ae5f96b36d2d830e0c8ef0326efebb37
         | 7 => 0x4d8ffa9b55692989b0177242c3026cb3ca7fdfa6be6
         | 8 => 0x9473b9b02df5add5643dcdc5258b7e41bc0333af9
         | 9 => 0xf568dbd00e339c863d5ca6dd144c8f493042cbe
         | 10 => 0x16d42f7a79a4312a2d7958136609f87a4fc796
         | 11 => 0x1f7127785daa942d01c72a5ec4641bcd0ff0
         | _ => 0
     | 1 =>
         match m with
         | 0 => 0x2e529ebd58f68740dca6fe817164ab4508dd429fcaabd15db0ad69
         | 1 => 0xa992a584fcf4f50642527c351daa31b4135e1ce9235ea73f7df6c
         | 2 => 0x4e7e99b81c0539e4475e9272d754251f5dd627703355d17bc0e4
         | 3 => 0x126400da138f31ca38eab0b7feb1f410e25c418d056cf8595b2
         | 4 => 0x315ed9330404da7884a954b0d1d2650a83426dbb1936697d7
         | 5 => 0x6a702ace2d3a54dfbb7d3c08dd0a964970f646586737733
         | 6 => 0xc2a11f193fdbaf7f0db695e1adc3f74070d3b7b1c74a4
         | 7 => 0x13a4ec8b191185548f5be40fd98f25420a18a40a9602
         | 8 => 0x1ce124adfae134388dab3189a91d7937ce2f47e476
         | 9 => 0x278477adb18fdf3bb734ff08e695425036701729
         | 10 => 0x332687e716ba5f726a6a9e4f9bf2895a17a7aa
         | _ => 0
     | 2 =>
         match m with
         | 0 => 0x22500c4ced350e7ec96cc3fbbd1795dd444aff797964e0a95e2d4933
         | 1 => 0xaab2d682b16d888890ccb43110225e6f020d68308ba0ee2cbc8cfc
         | 2 => 0x21494eec50ac941c25df73e0df6b48970987d9c7d4cdb11cd8d89
         | 3 => 0x4eaff9a6d89646972d4f9c9ee07bf1334e4e98ac24c3c908f01
         | 4 => 0x9b4271d4628d2577f8ca19e75fdee8d5efe1cd8a4c5c012e2
         | 5 => 0x10c6c43cc983812ca319bfb5b663110c1c9b0698dd58387b
         | 6 => 0x1a2f195e6b08a00b92ce20104045dded0eac7fe8a178ee
         | 7 => 0x25b5797c1cc8b4702b3393c0a3f4bee86d7b9a253543
         | 8 => 0x32f57566f2d9dcdd2f6c4b5b9c27f613768851c237
         | 9 => 0x41761989a66e320fbbef6cd2e28132fa65ef70b9
         | _ => 0
     | 3 =>
         match m with
         | 0 => 0xd6b730f2ad8a06e8a724068836339f4584b37dce236a749865ef3f24
         | 1 => 0x28fd78c5b028736fe678b4d5414824b0de1a92991126b2dc8647cf1
         | 2 => 0x5f3e9466e99210fb7c570504056a094ba6cc68796bde7141fbd39
         | 3 => 0xb99a038af0ea32d27f3090a08bd8a4e9e06624b67fd53385b04
         | 4 => 0x13efa8b4fe0116b5d2c60c9e33fee27b099762207123e33483
         | 5 => 0x1f1a1433728c3b0451db57b691aa9d36b38eb8485e883a15
         | 6 => 0x2ced2ae596ae28c10945ccb970061b6e343f66aefebaea
         | 7 => 0x3d00c11a393dfc2e2a8e28113f4421c8c0f2f3cb11f2
         | 8 => 0x4ecb27ab99b3036f54334a9f57c8f26089cd0f4c13
         | _ => 0
     | 4 =>
         match m with
         | 0 => 0x2a464622b4dab6bb1ef943688381ab625b2cf28747782a07afb8f830b
         | 1 => 0x65ef8ffcf94eaa86b4d1c4892e787d22b84723d5208d6b941c62789
         | 2 => 0xcae69ec05dc70a00cd92341304b4b7f0da0482e2ad9c1ae3213cb
         | 3 => 0x16221a02c1800c832c780d6d48d58316ec973b2e088f70569222
         | 4 => 0x23040e00177166c5cbf27619ccec4144829d6d9aeb03fa00d2
         | 5 => 0x334294379ef8bca0995ab61597b90c764cdde6d38f052f6c
         | 6 => 0x467b12a93e9030d0243aff9f01676ddb8cd8b87c866a3c
         | 7 => 0x5c15e64351e154172328666c26e8357a0b4cf445fd6f
         | _ => 0
     | 5 =>
         match m with
         | 0 => 0x64786dab1b15961d8101820ec3f219d91d2c4ddd412e74d3c4bb3264c
         | 1 => 0xd15ee8fe826651cf0e433e87baa539ceb8d232ef17201af70339cd2
         | 2 => 0x178a533eadd6c463bb41000091a2bd832bba6e954ffc12c8f8ee00
         | 3 => 0x261c68768ce504a5f1e7745c5cac843798f0928acb14b32cb501
         | 4 => 0x38e50b44121140f07f6144ad2d0436a96db37945919319e49b
         | 5 => 0x4f961e0b00a8bff3d62b60e3d0c1452a60fad106ef6f3f64
         | 6 => 0x699229a297684a03010a621870faae656a3df91d2c36cf
         | _ => 0
     | 6 =>
         match m with
         | 0 => 0xcd92a0a650e6aeebeac85100b3379dc2924b62a2c97dfb768f9c23ab1
         | 1 => 0x182b165e97e9590fa08e9631d0f31a9da263b356468fe42062bc5484
         | 2 => 0x28613b3bd807e56db878ffb8edea5c64b78bbef2bb2555f8d66665
         | 3 => 0x3dcaa181856c44f035c032e61a7bb8cca49017bbbe2e09f567e6
         | 4 => 0x58413c35f5fd37778adbc8928b8fed72b4a9604d484a8353bf
         | 5 => 0x7730f4368d67d589a17bfb9ba88ca8111e87e07b050de997
         | _ => 0
     | 7 =>
         match m with
         | 0 => 0x17f51f934d78d4a96a8aa428091e0ddea943be1350f2597e73dabb608b
         | 1 => 0x29b5298ea7e5f74d566a3edd06cf55e547254d81a33e386c38d24476
         | 2 => 0x41ca21ff03419099fa1f01715da968d351b6c1f3fbe265e08a96b4
         | 3 => 0x60476c4dd829168f8e5168610970fd7f206832590db52cd52ca3
         | 4 => 0x84b82ae6d30c64b87f54b73256b3366403cc91b42bf6abce97
         | _ => 0
     | 8 =>
         match m with
         | 0 => 0x29ec050d53925f0d47f647a1cbafe4ef0be47add2b7e736ca7333449d3
         | 1 => 0x44a3fa35c5edb1f66fd6432bebf592687aff7bd0852ab52595dd9398
         | 2 => 0x6759032295d4f96e90b07953ad413c8a7d63ad3cec4d04a46cdf94
         | 3 => 0x91ccdef2fc6d963c2f211cdc2eae3775cbbb461e27349e33f1b1
         | _ => 0
     | _ => 0
 | 10 =>
    match k with
    | 0 =>
        match m with
        | 2 => 0x6eb37dbe2fd27ec415e2a79688f28f3bcd06ac782aab82ad1526
        | 3 => 0xa803d295e3fb86eafdf20ec9d6fb7c94b76bec11bd966072e43
        | 4 => 0x56186cd527351a55d200d920bce5495f6ee2fc90d36f2c0aeb
        | 5 => 0x17ea145ab6c369fff49a2370dc1ed0b1d39244a8b0fbe94a7
        | 6 => 0x4684aeda5fb6463648ec2252984dec958835f0ad1f7ea75
        | 7 => 0x9bbf18fb600c841b548fda7c05db91882df4fde429c94
        | 8 => 0x11c2313f9bde7223664c61ddcbfeea62df05d2941c50
        | 9 => 0x1c5124bfa863097005262a6a936eec4466cfd51a44
        | 10 => 0x28dcaa7502f79389aff7e94ce288c66a98879c49
        | 11 => 0x369e1fde1cf1da0db4c8ea784792597ab374b1
        | _ => 0
    | 1 =>
        match m with
        | 0 => 0xef03876b40c1c0d6df0e2dbc33fc41c18af37946d8034dc15d28c03c
        | 1 => 0x21a0bc2732b53c7778ad98826602c2611f066ebff46d9b64bf0ad129
        | 2 => 0xd1ee0d56ed4c5084064021539d96eec9f1bdbc7d6a068e0e7f30f6
        | 3 => 0x2bfb57204d9112f0e52313eaa165594497f9b23cf718e6e4a9c54
        | 4 => 0x6ccadc7d4c8830a2e1a0db4d13561741d8b26aa6e666641ee95
        | 5 => 0xdc40206e18634043392d1c9dc4caa187da18beafd70e4d358
        | 6 => 0x17f5d0f0b09e05b0d5b1d6ebaf25bda66d2d1763d0b6dafc
        | 7 => 0x253a8e07cc337a423f470b7b277087b4747983f50818ed
        | 8 => 0x3504614f4447b8f13153b3423df9cbdfd17b2db31d1d
        | 9 => 0x467ed1f11525ba2809d0ea7ba89122f7f963a35b3a
        | 10 => 0x58b6400a74f4b255b91ca6095bf888d956f67575
        | _ => 0
    | 2 =>
        match m with
        | 0 => 0x6a9507772caa9e30a22072efe110e4b961d9600794876312bc413c7ea0
        | 1 => 0x1c8603a9a5d97a7dd1d26c1988d963cf8f55d1b553ded3bfcf38734f6
        | 2 => 0x4fe25ba5ae75485661f71405ecf7a5c6e589d3a766cf973411b84b5
        | 3 => 0xadec6bbc772a538b48d943181dfb16fce40069fc1f8f5a1b55474
        | 4 => 0x142ba5f7783822f4accfc83cfb264983ae4943bfb28502e40ed1
        | 5 => 0x21438b26849695fba283b19aeeb9714f9308e65ff895de7211
        | 6 => 0x31fe39d8757dec609edac4b5fafbfb51d0f03058da4443c8
        | 7 => 0x45c2470a97df331d961ff219fa915d358f0fe4a24b4122
        | 8 => 0x5ba3dac44d66c90ba26dc9796dbd0d09928449995269
        | 9 => 0x728b4f7d4da381787971e80f25bcf26e25ed21e7a3
        | _ => 0
    | 3 =>
        match m with
        | 0 => 0x24ff81bb5a94b40bf9b3f39384070dff4496aa01e16f7de9dd38402eaeb
        | 1 => 0x64dca1a8e2c51ff911bd8611c2be997144b6931aca48a85a739adcefb
        | 2 => 0xd6f8725abfc5865f90c50c569335fe80b533bb8ad489d3296046e27
        | 3 => 0x1884d61569d1fb0c2a8f4ca413f47370cffb922bfbcfd311981bfe
        | 4 => 0x2816a8696bfb44493c85b32e49bab4197e3f0a7a6f167c603c7e
        | 5 => 0x3c20af3df7fe56d5d9b0a0000b2d0c70bf93a1b27a2787bbc0
        | 6 => 0x54111125539cdaf179f609dd8ff63e5faae349aff831df6c
        | 7 => 0x6eeb45e79884308b9ebd009fe4577c8aef5a811c0b6050
        | 8 => 0x8b70901c22b15e0ffe29ae32797ad34ba67df1745fa2
        | _ => 0
    | 4 =>
        match m with
        | 0 => 0x6be464e48001b88ae9004f8489f8ae47de8e805dd1aabe4b8a87fa69e50
        | 1 => 0xed1b6ee82dec06298805d8d516446acd3eed627f3bf4f239ede26aff6
        | 2 => 0x1b740e0f7f9609439745aeccb20077f07d01de7d6a95ae25cb60b5c2
        | 3 => 0x2d59ed057825286cfd0fd8ffa496d361babf6101fc9d8bd118cfb7
        | 4 => 0x44c0ee69d5c37a4a43195bcfd7c8d8bc20bfcea23244eae1b4e8
        | 5 => 0x613a4376fb770a359a0e032882a04fa06f84595dd9ec64f1d2
        | 6 => 0x81c4a1cd2cc5cf9b954a60b662480fda5bef0368890342f0
        | 7 => 0xa4fb888e56c1baa3116759976617eec8ab6ceaf1205a6a
        | _ => 0
    | 5 =>
        match m with
        | 0 => 0xf239fd8296cccf239ba2ccf35af39c9d2af946608567b145f5d18f76ac8
        | 1 => 0x1d2c8da43d436c3a64dd6a6d0a5fa1ce71080737866ae04a30b7fa8462
        | 2 => 0x315d94730bdb50eafb7ef8e4b1ac40c8b6d6e9dccfcb1ec933dd1db5
        | 3 => 0x4c37ccdd91596b7a2a7a0c80a2a2d6bd5986870dafe9f6932d8503
        | 4 => 0x6d95e3a9c7df38474bc52852e30c7fe970881076d4ede72b9ea2
        | 5 => 0x948ce8b9e8a6616e15013fc06a3204a40baed85d72c971fb2b
        | 6 => 0xbf9cbd9ee92e783ddd31b97f64fe7eab22a025c95fe6d0f2
        | _ => 0
    | 6 =>
        match m with
        | 0 => 0x1d9d99624c6ab8af8acb8bf0c29ae4657d012aed72ff929733f442c1842a
        | 1 => 0x3414a0a8f895c6a05b1259a19644f86d6a01f5d9e826f99785806c4261
        | 2 => 0x528396017e00812b11e4d37389dac8962b2110eb75b627a80bda5a0d
        | 3 => 0x791a5b31d27ae07c9a3532a6a48e8485e00cdd48b8b180f365636f
        | 4 => 0xa7328f750b2258987cfb8de248c79c4526af36347111dabc6277
        | 5 => 0xdb4b7bbf240c623acde9bdcdfafa98ff0316248e4cf09fe0c8
        | _ => 0
    | 7 =>
        match m with
        | 0 => 0x35383338997691780c0f8ba1035b037515b081bba4e4beecfc84412e8b3b
        | 1 => 0x575d9aef55e431d0d8f313f6377ff783f58599fa6ae6da55264f273fb4
        | 2 => 0x83855d386239cbf5a8793d69275501a7bb94b34835af643d95c6f8f8
        | 3 => 0xb96869c979917e8d5a5ce2bc96100e45863b6ea5e6ca0fa0ee8f94
        | 4 => 0xf7b9723624def5724ed72137bb6667bc21bafadef0879eb1549e
        | _ => 0
    | 8 =>
        match m with
        | 0 => 0x5a43e8ad41682930d33911c1d3a847c729a6e5918a2c0fb19b76bc5b0659
        | 1 => 0x8c57b862899bbaa21eeac6c40fca07f353620949a416fe00976409185d
        | 2 => 0xcab1bc0d14bc19c8490ddf23f83f612a48b8d7dc849ca6b03de320bc
        | 3 => 0x11463daca0497738054ffd8cbf2abab539065532f156a10b9730b7f
        | _ => 0
    | _ => 0
 | _ => 0
def radLeaf11_32 (idx : ℕ) : ℕ :=
 if idx ≥ 352 * 9 then 0 else
 let m := idx % 32
 let jk := idx / 32
 rawRad11_32 (jk / 9) (jk % 9) m
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_0 : NatBank := eval% NatBank.build radLeaf11_32 8 0 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_1 : NatBank := eval% NatBank.build radLeaf11_32 8 1 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_2 : NatBank := eval% NatBank.build radLeaf11_32 8 2 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_3 : NatBank := eval% NatBank.build radLeaf11_32 8 3 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_4 : NatBank := eval% NatBank.build radLeaf11_32 8 4 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_5 : NatBank := eval% NatBank.build radLeaf11_32 8 5 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_6 : NatBank := eval% NatBank.build radLeaf11_32 8 6 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_7 : NatBank := eval% NatBank.build radLeaf11_32 8 7 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_8 : NatBank := eval% NatBank.build radLeaf11_32 8 8 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_9 : NatBank := eval% NatBank.build radLeaf11_32 8 9 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_10 : NatBank := eval% NatBank.build radLeaf11_32 8 10 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_11 : NatBank := eval% NatBank.build radLeaf11_32 8 11 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_12 : NatBank := eval% NatBank.build radLeaf11_32 8 12 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_13 : NatBank := eval% NatBank.build radLeaf11_32 8 13 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_14 : NatBank := eval% NatBank.build radLeaf11_32 8 14 16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def radSub_15 : NatBank := eval% NatBank.build radLeaf11_32 8 15 16
def radBank11_32 : NatBank := (.bit (.bit (.bit (.bit radSub_0 radSub_8) (.bit radSub_4 radSub_12)) (.bit (.bit radSub_2 radSub_10) (.bit radSub_6 radSub_14))) (.bit (.bit (.bit radSub_1 radSub_9) (.bit radSub_5 radSub_13)) (.bit (.bit radSub_3 radSub_11) (.bit radSub_7 radSub_15))))
def rad11_32 (j k m : ℕ) : ℕ :=
 if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank11_32.get ((j * 9 + k) * 32 + m) else 0
def quota11_32 : ℕ → List (ℕ × ℕ × ℕ)
 | 0 => [(0,64360925,152042271121), (1,1221590643655,21590002499182), (2,827608859,945545198), (3,1119,16523)]
 | 1 => [(0,64360925,152042271121), (1,1221590643655,21590002499182), (2,827608859,945545198), (3,1119,16523)]
 | 2 => [(0,64360925,152042271121), (1,1221590643655,21590002499182), (2,827608859,945545198), (3,1119,16523)]
 | 3 => [(0,64360925,152042271121), (1,1221590643655,21590002499182), (2,827608859,945545198), (3,1119,16523)]
 | 4 => [(0,394586271260,19917537516851), (1,1072737217359164,1414145163696421), (2,6341,28613)]
 | 5 => [(0,394586271260,19917537516851), (1,1072737217359164,1414145163696421), (2,6341,28613)]
 | 6 => [(0,14211003842,49423170017), (1,35212166175,49423170017)]
 | 7 => [(0,14211003842,49423170017), (1,35212166175,49423170017)]
 | 8 => [(0,5738338,8499673), (1,2761335,8499673)]
 | 9 => [(0,5738338,8499673), (1,2761335,8499673)]
 | 10 => [(0,146,161), (1,15,161)]
 | 11 => [(0,146,161), (1,15,161)]
 | _ => [(0, 1, 1)]
def scalar0_11_32 : ℕ → ℕ
 | 9 => 0x731410fbd8f7fa08eea363c68be1179cf6d7
 | 10 => 0xbc0c48cebfc6f4c4fa91276e31d93b6f187f
 | 11 => 0x12a6429d0e22dac3ebef29c0f9c65ba78e75c
 | _ => 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank11_11_32 : PairBank := eval%
 buildGuardBank 11 9 stateBankCell gBankQ11 padLoOnes padHiOnes
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank10_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 10 bank11_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank9_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 9 bank10_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank8_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 8 bank9_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank7_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 7 bank8_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank6_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 6 bank7_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank5_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 5 bank6_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank4_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 4 bank5_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank3_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 3 bank4_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank2_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 2 bank3_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank1_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 1 bank2_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def bank0_11_32 : PairBank := eval%
 buildStepBankFast 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank
  panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes 0 bank1_11_32
def bankAt11_32 : ℕ → PairBank
 | 0 => bank0_11_32 | 1 => bank1_11_32 | 2 => bank2_11_32 | 3 => bank3_11_32
 | 4 => bank4_11_32 | 5 => bank5_11_32 | 6 => bank6_11_32 | 7 => bank7_11_32
 | 8 => bank8_11_32 | 9 => bank9_11_32 | 10 => bank10_11_32 | _ => bank11_11_32
noncomputable section
def V11_32 : ChainDetailed.Page := pageOf 11 9 bankAt11_32
def Oe11_32 : ExactOffers := exactOffersOf 11 32 rad11_32 quota11_32 sharedEBank
def O11_32 : Offers := offersOf 11 32 rad11_32 quota11_32 sharedEBank
def G11_32 : Mix.State → ℕ → ℚ := guardOf 11 gBankQ11
end
end Uniform2754.ChainDetailed.Product.Cell11_32
